module

public import AiMath.QuantumParallelFourierBias
public import AiMath.QuantumGoodParameters
public import AiMath.QuantumProbabilityDimensions
public import AiMath.QuantumTailLog

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Filter Topology
open OdlyzkoPoonen

/-- The good random parameters force the lower bound for every canonical
state and every binary POVM, simultaneously. -/
theorem canonical_error_lower_of_good {n : ℕ} (q : ℕ) (w : Cube n → Bool)
    (hγ0 : 0 < missingFraction n q) (hγ : missingFraction n q ≤ 1/2)
    (hρ : correlationThreshold n ≤ 1/2)
    (hgood : ¬badQuantumParameters n (missingFraction n q) w)
    (G : Matrix (RetainedFourier n q) (RetainedFourier n q) ℝ)
    (hG : G.PosSemidef) (hGc : (1-G).PosSemidef)
    (u : RetainedFourier n q → ℝ) (hu0 : ∀ S, 0 ≤ u S) (hu : ∑ S,(u S)^2=1) :
    (missingFraction n q/2)*(1-canonicalRelativeDefect n (missingFraction n q)) ≤
      canonicalAverageError (fun x => fairSign (w x)) q G u := by
  have hb := canonicalAverageError_lower (fun x => fairSign (w x)) q (correlationThreshold n)
    (fun x => by simpa [pow_two] using fairSign_sq (w x))
    (Real.sqrt_nonneg _) hρ (good_parameters_autocorrelation_upper _ w hgood)
    hγ G hG hGc u hu0 hu
  rw [realFourierKappa_eq_quantumKappa] at hb
  have hk := good_parameters_gammaKappa_le_sqrt (missingFraction n q) hγ0 w hgood
  have hs := Real.sqrt_le_sqrt hk
  apply le_trans ?_ hb
  unfold canonicalRelativeDefect
  have hm := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 8*missingFraction n q)
  nlinarith

/-- Existence of even one canonical measurement below the uniform lower bound
is a finite truth-table event; matrices and states are quantified without any
assumption of an optimizer. -/
def badCanonicalError (n q : ℕ) (w : Cube n → Bool) : Prop :=
  ∃ (G : Matrix (RetainedFourier n q) (RetainedFourier n q) ℝ)
    (u : RetainedFourier n q → ℝ),
    G.PosSemidef ∧ (1-G).PosSemidef ∧ (∀ S, 0 ≤ u S) ∧ (∑ S,(u S)^2=1) ∧
    canonicalAverageError (fun x => fairSign (w x)) q G u <
      (missingFraction n q/2)*(1-canonicalRelativeDefect n (missingFraction n q))

 theorem badCanonicalError_probability_bound (n q : ℕ)
    (hγ0 : 0 < missingFraction n q) (hγ : missingFraction n q ≤ 1/2)
    (hρ : correlationThreshold n ≤ 1/2) :
    uniformProbability (badCanonicalError n q) ≤
      2/(Fintype.card (Cube n):ℝ)+3*Real.sqrt (missingFraction n q) := by
  have hm : uniformProbability (badCanonicalError n q) ≤
      uniformProbability (badQuantumParameters n (missingFraction n q)) := by
    apply uniformProbability_mono
    rintro w ⟨G,u,hG,hGc,hu0,hu,hbad⟩
    by_contra hgood
    have hl := canonical_error_lower_of_good q w hγ0 hγ hρ hgood G hG hGc u hu0 hu
    exact (not_lt_of_ge hl) hbad
  exact hm.trans (quantum_good_parameters_probability hγ0)

/-- Almost all truth tables satisfy the canonical uniform-input lower bound
along every actual nonempty tail tending to zero. Boundary conditions are
only eventual: n=0 is not excluded by an impossible all-n hypothesis. -/
theorem badCanonicalError_probability_tendsto (q : ℕ → ℕ)
    (hqn : ∀ᶠ n in atTop, q n<n)
    (hγ : Tendsto (fun n => missingFraction n (q n)) atTop (𝓝 0)) :
    Tendsto (fun n => uniformProbability (badCanonicalError n (q n))) atTop (𝓝 0) := by
  have hg0 : ∀ᶠ n in atTop, 0<missingFraction n (q n) := by
    filter_upwards [hqn] with n hn
    rw [missingFraction_eq_binomialTail]
    exact binomialTail_pos hn
  have hgsmall : ∀ᶠ n in atTop, missingFraction n (q n) ≤ 1/2 := by
    filter_upwards [hγ.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with n hn
    exact hn.le
  have hrsmall : ∀ᶠ n in atTop, correlationThreshold n ≤ 1/2 := by
    filter_upwards [correlationThreshold_tendsto.eventually
      (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with n hn
    exact hn.le
  have hb : Tendsto (fun n => 2/(Fintype.card (Cube n):ℝ)+
      3*Real.sqrt (missingFraction n (q n))) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := (2:ℝ))).div_atTop cubeCard_tendsto
    have h2 := hγ.sqrt.const_mul 3
    simpa using h1.add h2
  apply squeeze_zero' (Filter.Eventually.of_forall (fun n => uniformProbability_nonneg _)) ?_ hb
  filter_upwards [hg0,hgsmall,hrsmall] with n hn0 hng hnr
  exact badCanonicalError_probability_bound n (q n) hn0 hng hnr

#print axioms canonical_error_lower_of_good
#print axioms badCanonicalError_probability_tendsto
end AiMath.Quantum
