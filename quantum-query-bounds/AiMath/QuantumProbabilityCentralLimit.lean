module

public import AiMath.QuantumProbabilityMovingCDF

@[expose] public section

namespace AiMath.Quantum
open MeasureTheory ProbabilityTheory Filter Set Topology
open OdlyzkoPoonen
open scoped Classical

theorem quantumProbability_not {α : Type*} [Fintype α] [Nonempty α] (E : α → Prop) :
    uniformProbability (fun a => ¬E a)=1-uniformProbability E := by
  have h := uniformProbability_sub_of_imp (fun _ : α => True) E (fun _ _ => trivial)
  simpa only [uniformProbability_true, true_and] using h.symm

theorem binomial_cdf_eq_standardized {n : ℕ} (hn : 0<n) (q : ℕ) :
    1-binomialTail n q = uniformProbability (fun w : Fin n → Bool =>
      standardizedCount n w≤(2*(q:ℝ)-(n:ℝ))/Real.sqrt (n:ℝ)) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hnR
  have he : (fun w : Fin n → Bool => ¬q<trueBitCount w) =
      (fun w => standardizedCount n w≤(2*(q:ℝ)-(n:ℝ))/Real.sqrt (n:ℝ)) := by
    funext w
    apply propext
    rw [standardizedCount_eq, div_le_div_iff_of_pos_right hs]
    constructor
    · intro hw
      have hwN : trueBitCount w≤q := by omega
      have hwR : (trueBitCount w:ℝ)≤q := by exact_mod_cast hwN
      linarith
    · intro hw
      have hwR : (trueBitCount w:ℝ)≤q := by linarith
      have hwN : trueBitCount w≤q := by exact_mod_cast hwR
      omega
  unfold binomialTail
  rw [← quantumProbability_not]
  rw [he]

noncomputable def centralBudget (c : ℝ) (n : ℕ) : ℕ :=
  ⌊(n:ℝ)/2+c*Real.sqrt (n:ℝ)⌋₊

theorem centralBudget_standard_cutoff_tendsto {c : ℝ} (hc : 0≤c) :
    Tendsto (fun n : ℕ => (2*(centralBudget c n:ℝ)-(n:ℝ))/Real.sqrt (n:ℝ))
      atTop (𝓝 (2*c)) := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hI : Tendsto (fun n : ℕ => (Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN)
  have hlo : Tendsto (fun n : ℕ => 2*c-2*(Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 (2*c)) := by
    simpa using tendsto_const_nhds.sub (hI.const_mul 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hnR
    have hf := Nat.lt_floor_add_one ((n:ℝ)/2+c*Real.sqrt (n:ℝ))
    apply (le_div_iff₀ hs).mpr
    have he : (2*c-2*(Real.sqrt (n:ℝ))⁻¹)*Real.sqrt (n:ℝ)=2*c*Real.sqrt (n:ℝ)-2 := by
      field_simp <;> ring
    rw [he]
    change 2*c*Real.sqrt (n:ℝ)-2≤2*(⌊(n:ℝ)/2+c*Real.sqrt (n:ℝ)⌋₊:ℝ)-(n:ℝ)
    linarith
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hnR
    have ht : 0≤(n:ℝ)/2+c*Real.sqrt (n:ℝ) := by positivity
    have hf := Nat.floor_le ht
    apply (div_le_iff₀ hs).mpr
    change 2*(⌊(n:ℝ)/2+c*Real.sqrt (n:ℝ)⌋₊:ℝ)-(n:ℝ)≤2*c*Real.sqrt (n:ℝ)
    linarith

/-- The actual central binomial CDF, including the integer rounding. -/
theorem binomial_central_limit {c : ℝ} (hc : 0≤c) :
    Tendsto (fun n : ℕ => 1-binomialTail n (centralBudget c n)) atTop
      (𝓝 (standardNormalCDF (2*c))) := by
  have h := standardizedCount_moving_cdf_tendsto
    (fun n : ℕ => (2*(centralBudget c n:ℝ)-(n:ℝ))/Real.sqrt (n:ℝ))
    (centralBudget_standard_cutoff_tendsto hc)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  exact (binomial_cdf_eq_standardized (by omega : 0<n) _).symm

theorem binomial_parity_parameter_limit {c : ℝ} (hc : 0≤c) :
    Tendsto (fun n : ℕ => 2*(1-binomialTail n (centralBudget c n))-1) atTop
      (𝓝 (2*standardNormalCDF (2*c)-1)) :=
  ((binomial_central_limit hc).const_mul 2).sub_const 1

#print axioms binomial_central_limit
#print axioms binomial_parity_parameter_limit
end AiMath.Quantum
