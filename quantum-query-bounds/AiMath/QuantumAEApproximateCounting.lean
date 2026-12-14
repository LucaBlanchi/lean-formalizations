module

public import AiMath.QuantumAEUniformCounting
public import AiMath.QuantumAEOutputMass

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Cslib.Quantum Papers.arxiv_2608_00741 PaperLib.QueryComplexity
attribute [local instance] Classical.propDecidable

 theorem ae_raw_nonempty {S W : Type*} [Fintype S] [Fintype W]
    (C : QuantumOracleCircuit S W) : Nonempty (S×OracleMode×W) := by
  by_contra h
  letI : IsEmpty (S×OracleMode×W) := ⟨fun z=>h ⟨z⟩⟩
  have hz : C.init=0 := by ext z; exact isEmptyElim z
  have hn := C.init_norm
  rw [hz,norm_zero] at hn
  norm_num at hn

 theorem ae_radius_uniform {a : ℝ} (ha0 : 0≤a) (ha1 : a≤1)
    (t : ℕ) (ht : 1≤t) :
    Real.sqrt (a*(1-a))/(t:ℝ)+1/(t:ℝ)^2≤(1/2:ℝ)/(t:ℝ)+1/(t:ℝ)^2 := by
  have hs : Real.sqrt (a*(1-a))≤(1/2:ℝ) := by
    have hnon : 0≤a*(1-a) := mul_nonneg ha0 (sub_nonneg.mpr ha1)
    have he := Real.sq_sqrt hnon
    nlinarith [Real.sqrt_nonneg (a*(1-a)),sq_nonneg (a-1/2)]
  exact add_le_add
    (div_le_div_of_nonneg_right hs (by positivity : 0≤(t:ℝ))) le_rfl

/-- Actual approximate counting in the common modulus-two readout model.
The output alphabet is finite, so this program can be used as the first stage
of adaptive readout composition. Its cap holds on every input and outcome. -/
theorem approximate_counting_readout {n : ℕ} (anchor : Fin n) (t : ℕ) (ht : 1≤t)
    {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1) :
    ∃ (X W : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Fintype W)
      (T : ℕ) (B : ReadoutAlgorithm n 2 W X T) (est : X→ℝ),
      T≤64*t*(Nat.ceil (9*Real.log (1/δ))+1) ∧
      (∀z,0≤est z ∧ est z≤n) ∧
      ∀x:Cube n,
        1-δ≤∑p,if |est (B.readout p)-(∑i:Fin n,if x i then (1:ℝ) else 0)|≤
          (n:ℝ)*((1/2:ℝ)/(t:ℝ)+1/(t:ℝ)^2) then
          Complex.normSq ((B.finalState x).ofLp p) else 0 := by
  classical
  have hn : 0<n := lt_of_le_of_lt (Nat.zero_le anchor.val) anchor.isLt
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  obtain ⟨H,hH⟩ := countUniformUnitary_exists anchor
  obtain ⟨W,hF,hD,C,est,hcap,hest,hmain⟩ :=
    quantum_amplitude_estimation (anchor,false) (countConjugateProjection H)
      (countConjugateProjection_orthogonal H) t ht hδ0 hδ1
  letI : Fintype W := hF
  letI : DecidableEq W := hD
  let Z := (Fin n×Bool)×OracleMode×W
  letI : Inhabited Z := ⟨Classical.choice (ae_raw_nonempty C)⟩
  obtain ⟨B,hB⟩ := ae_readout_exists anchor H C (id : Z→Z)
  refine ⟨Z,QueryWorkspace n (Fintype.card (CountOracleTag n W)+1),inferInstance,
    inferInstance,inferInstance,2*C.queries,B,(fun z=>(n:ℝ)*est z),?_,?_,?_⟩
  · calc
      2*C.queries≤2*(32*t*(Nat.ceil (9*Real.log (1/δ))+1)) := Nat.mul_le_mul_left 2 hcap
      _ = 64*t*(Nat.ceil (9*Real.log (1/δ))+1) := by ring
  · intro z
    constructor
    · exact mul_nonneg hnR.le (hest z).1
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left (hest z).2 hnR.le
  · intro x
    let count : ℝ := ∑i:Fin n,if x i then (1:ℝ) else 0
    let a : ℝ := count/(n:ℝ)
    have hc0 : 0≤count := Finset.sum_nonneg fun i hi=>by split_ifs <;> norm_num
    have hc1 : count≤(n:ℝ) := by
      calc
        count≤∑_i:Fin n,(1:ℝ) := Finset.sum_le_sum fun i hi=>by split_ifs <;> norm_num
        _ = n := by simp
    have ha0 : 0≤a := div_nonneg hc0 hnR.le
    have ha1 : a≤1 := (div_le_one hnR).mpr hc1
    have heq : (n:ℝ)*a=count := by dsimp [a]; field_simp
    have hgood := hmain (aeCountingOracle H x)
    simp only [aeCountingOracle_mass anchor H hH x] at hgood
    rw [ae_output_outerMeasure_eq_mass] at hgood
    have hscaled (z : Z)
        (hz : |est z-a|≤Real.sqrt (a*(1-a))/(t:ℝ)+1/(t:ℝ)^2) :
        |(n:ℝ)*est z-count|≤(n:ℝ)*((1/2:ℝ)/(t:ℝ)+1/(t:ℝ)^2) := by
      rw [←heq,←mul_sub,abs_mul,abs_of_nonneg hnR.le]
      exact mul_le_mul_of_nonneg_left (hz.trans (ae_radius_uniform ha0 ha1 t ht)) hnR.le
    calc
      1-δ≤∑z:Z,if |est z-a|≤Real.sqrt (a*(1-a))/(t:ℝ)+1/(t:ℝ)^2 then
          Complex.normSq ((C.run (aeCountingOracle H x)).ofLp z) else 0 := hgood
      _ ≤ ∑z:Z,if |(n:ℝ)*est z-count|≤(n:ℝ)*((1/2:ℝ)/(t:ℝ)+1/(t:ℝ)^2) then
          Complex.normSq ((C.run (aeCountingOracle H x)).ofLp z) else 0 := by
        apply Finset.sum_le_sum
        intro z hz
        by_cases hg : |est z-a|≤Real.sqrt (a*(1-a))/(t:ℝ)+1/(t:ℝ)^2
        · simp only [hg,hscaled z hg,ite_true]
          exact le_rfl
        · simp only [hg,ite_false]
          split_ifs <;> simp [Complex.normSq_nonneg]
      _ = _ := by
        exact (hB x
          {z : Z | |(n:ℝ)*est z-count|≤(n:ℝ)*((1/2:ℝ)/(t:ℝ)+1/(t:ℝ)^2)}).symm

#print axioms approximate_counting_readout
end AiMath.Quantum
