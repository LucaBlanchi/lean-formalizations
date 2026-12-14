module

public import AiMath.QuantumProbabilityCube
public import AiMath.QuantumProbabilityWalsh

@[expose] public section

namespace AiMath.Quantum
open OdlyzkoPoonen
open scoped BigOperators Classical

/-- The finite threshold in the union-bound estimate, with N=2^n. -/
noncomputable def correlationThreshold (n : ℕ) : ℝ :=
  Real.sqrt (8*Real.log (Fintype.card (Cube n):ℝ)/(Fintype.card (Cube n):ℝ))

theorem cubeAutocorrelation_high_probability (n : ℕ) :
    uniformProbability (fun w : Cube n → Bool =>
      ∃ z : Cube n, z ≠ (fun _ => false) ∧
        correlationThreshold n ≤ |finiteAutocorrelation (cubeTranslate z) w|) ≤
      2/(Fintype.card (Cube n):ℝ) := by
  have hN : (0:ℝ)<Fintype.card (Cube n) := by exact_mod_cast Fintype.card_pos
  have hN1 : (1:ℝ)≤Fintype.card (Cube n) := by exact_mod_cast Fintype.card_pos
  have harg : 0≤8*Real.log (Fintype.card (Cube n):ℝ)/(Fintype.card (Cube n):ℝ) :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hN1)) hN.le
  have hs : correlationThreshold n ^2 =
      8*Real.log (Fintype.card (Cube n):ℝ)/(Fintype.card (Cube n):ℝ) :=
    Real.sq_sqrt harg
  have hexp : Real.exp (-(Fintype.card (Cube n):ℝ)*correlationThreshold n^2/4) =
      1/(Fintype.card (Cube n):ℝ)^2 := by
    rw [hs]
    have he : -(Fintype.card (Cube n):ℝ)*
        (8*Real.log (Fintype.card (Cube n):ℝ)/(Fintype.card (Cube n):ℝ))/4 =
        -Real.log ((Fintype.card (Cube n):ℝ)^2) := by
      rw [Real.log_pow]
      field_simp <;> ring
    rw [he, Real.exp_neg, Real.exp_log (pow_pos hN 2)]
    simp only [one_div]
  calc
    _ ≤ (↑(Fintype.card (Cube n)-1):ℝ) *
        (2*Real.exp (-(Fintype.card (Cube n):ℝ)*correlationThreshold n^2/4)) :=
      cubeAutocorrelation_max_tail (Real.sqrt_nonneg _)
    _ ≤ (Fintype.card (Cube n):ℝ) *
        (2*Real.exp (-(Fintype.card (Cube n):ℝ)*correlationThreshold n^2/4)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.sub_le (Fintype.card (Cube n)) 1
    _ = _ := by
      rw [hexp]
      field_simp <;> ring

/-- Both probabilistic hypotheses for the deterministic small-tail bound hold
outside an explicit bad event. Variance of κ is not used. -/
theorem quantum_good_parameters_probability {n : ℕ} {γ : ℝ} (hγ : 0<γ) :
    uniformProbability (fun w : Cube n → Bool =>
      (∃ z : Cube n, z ≠ (fun _ => false) ∧
        correlationThreshold n ≤ |finiteAutocorrelation (cubeTranslate z) w|) ∨
        (Real.sqrt γ)⁻¹≤quantumKappa w) ≤
      2/(Fintype.card (Cube n):ℝ)+3*Real.sqrt γ := by
  apply (uniformProbability_or_le_add _ _).trans
  exact add_le_add (cubeAutocorrelation_high_probability n) (quantumKappa_small_tail hγ)

open Filter Topology

theorem cubeCard_tendsto :
    Tendsto (fun n : ℕ => (Fintype.card (Cube n):ℝ)) atTop atTop := by
  simpa [Cube] using tendsto_pow_atTop_atTop_of_one_lt (r := (2:ℝ)) (by norm_num)

theorem correlationThreshold_tendsto : Tendsto correlationThreshold atTop (𝓝 0) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp cubeCard_tendsto
  have h8 : Tendsto (fun n : ℕ => 8*Real.log (Fintype.card (Cube n):ℝ)/
      (Fintype.card (Cube n):ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, id_eq, mul_div_assoc, mul_zero] using h.const_mul 8
  have heq : correlationThreshold = (fun n : ℕ => Real.sqrt
      (8*Real.log (Fintype.card (Cube n):ℝ)/(Fintype.card (Cube n):ℝ))) := by
    funext n
    simp [correlationThreshold, Cube]
  rw [heq]
  simpa only [Real.sqrt_zero] using h8.sqrt

theorem quantum_good_parameters_failure_tendsto (γ : ℕ → ℝ)
    (hγ : ∀ n, 0<γ n) (hlim : Tendsto γ atTop (𝓝 0)) :
    Tendsto (fun n => uniformProbability (fun w : Cube n → Bool =>
      (∃ z : Cube n, z ≠ (fun _ => false) ∧
        correlationThreshold n ≤ |finiteAutocorrelation (cubeTranslate z) w|) ∨
        (Real.sqrt (γ n))⁻¹≤quantumKappa w)) atTop (𝓝 0) := by
  have hb : Tendsto (fun n => 2/(Fintype.card (Cube n):ℝ)+3*Real.sqrt (γ n)) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := (2:ℝ))).div_atTop cubeCard_tendsto
    have h2 := hlim.sqrt.const_mul 3
    simpa using h1.add h2
  exact squeeze_zero (fun n => uniformProbability_nonneg _) (fun n =>
    quantum_good_parameters_probability (hγ n)) hb

#print axioms quantum_good_parameters_probability
end AiMath.Quantum
