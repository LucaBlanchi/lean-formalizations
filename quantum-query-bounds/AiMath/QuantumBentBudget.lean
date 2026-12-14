module

public import AiMath.QuantumBentParallel
public import AiMath.QuantumProbabilityCentralLimit
public import AiMath.QuantumProbabilityNormalProperties
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace AiMath.Quantum
open Filter Topology

noncomputable def bentSeparationBudget (n : ℕ) : ℕ :=
  ⌊(n:ℝ)/2+(n:ℝ)^(5/12:ℝ)⌋₊

theorem bentSeparationBudget_cutoff_tendsto :
    Tendsto (fun n : ℕ => (2*(bentSeparationBudget n:ℝ)-(n:ℝ))/Real.sqrt (n:ℝ))
      atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hI : Tendsto (fun n : ℕ => (Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN)
  have hsmall : Tendsto (fun n : ℕ => (n:ℝ)^(5/12:ℝ)/Real.sqrt (n:ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/12)).comp hN
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    rw [Real.sqrt_eq_rpow,←Real.rpow_sub hnR]
    norm_num
  have hlo : Tendsto (fun n : ℕ => 2*((n:ℝ)^(5/12:ℝ)/Real.sqrt (n:ℝ))-
      2*(Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (hsmall.const_mul 2).sub (hI.const_mul 2)
  have hhi : Tendsto (fun n : ℕ => 2*((n:ℝ)^(5/12:ℝ)/Real.sqrt (n:ℝ))) atTop (𝓝 0) := by
    simpa using hsmall.const_mul 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hnR
    have hf := Nat.lt_floor_add_one ((n:ℝ)/2+(n:ℝ)^(5/12:ℝ))
    apply (le_div_iff₀ hs).mpr
    have he : (2*((n:ℝ)^(5/12:ℝ)/Real.sqrt (n:ℝ))-
        2*(Real.sqrt (n:ℝ))⁻¹)*Real.sqrt (n:ℝ)=2*(n:ℝ)^(5/12:ℝ)-2 := by
      field_simp <;> ring
    rw [he]
    change 2*(n:ℝ)^(5/12:ℝ)-2≤2*(⌊(n:ℝ)/2+(n:ℝ)^(5/12:ℝ)⌋₊:ℝ)-(n:ℝ)
    linarith
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hnR
    have ht : 0≤(n:ℝ)/2+(n:ℝ)^(5/12:ℝ) := by positivity
    have hf := Nat.floor_le ht
    apply (div_le_iff₀ hs).mpr
    have he : (2*((n:ℝ)^(5/12:ℝ)/Real.sqrt (n:ℝ)))*Real.sqrt (n:ℝ)=2*(n:ℝ)^(5/12:ℝ) := by
      field_simp <;> ring
    rw [he]
    exact (by change 2*(⌊(n:ℝ)/2+(n:ℝ)^(5/12:ℝ)⌋₊:ℝ)-(n:ℝ)≤_; linarith)

theorem bentSeparationBudget_retained_limit :
    Tendsto (fun n : ℕ => retainedFraction n (bentSeparationBudget n)) atTop (𝓝 (1/2)) := by
  have h := standardizedCount_moving_cdf_tendsto
    (fun n => (2*(bentSeparationBudget n:ℝ)-(n:ℝ))/Real.sqrt (n:ℝ)) bentSeparationBudget_cutoff_tendsto
  rw [standardNormalCDF_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  rw [←binomial_cdf_eq_standardized (by omega) (bentSeparationBudget n)]
  have hc := retainedFraction_complement n (bentSeparationBudget n)
  rw [missingFraction_eq_binomialTail] at hc
  linarith

/-- The nonzero limiting parallel lower bound at the manuscript's explicit
budget, for every even dimension. The cited adaptive algorithm is separate. -/
theorem symmetricBentFunction_parallel_constant_lower {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, Even n →
      (1-1/Real.sqrt 2)/2-δ≤
        parallelAverageError n (bentSeparationBudget n) (symmetricBentFunction n) := by
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp bentSeparationBudget_retained_limit
  have h : Tendsto (fun n : ℕ => (1-Real.sqrt (retainedFraction n (bentSeparationBudget n)))/2)
      atTop (𝓝 ((1-1/Real.sqrt 2)/2)) := by
    have hh := ((tendsto_const_nhds (x:=(1:ℝ))).sub hs).div_const 2
    simpa [Real.sqrt_div] using hh
  have he := (tendsto_order.mp h).1 ((1-1/Real.sqrt 2)/2-δ) (by linarith)
  filter_upwards [he] with n hn hnEven
  exact hn.le.trans (symmetricBentFunction_parallel_lower hnEven _)

#print axioms bentSeparationBudget_retained_limit
#print axioms symmetricBentFunction_parallel_constant_lower
end AiMath.Quantum
