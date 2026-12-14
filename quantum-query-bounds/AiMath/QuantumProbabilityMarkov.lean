module

public import AiMath.QuantumProbabilityMoments

@[expose] public section

namespace AiMath.Quantum
open OdlyzkoPoonen
open scoped BigOperators Classical

/-- Markov inequality on the actual finite sample space. -/
theorem uniform_markov {α : Type*} [Fintype α] (X : α → ℝ)
    (hX : ∀ a, 0≤X a) {u : ℝ} (hu : 0<u) :
    uniformProbability (fun a => u≤X a) ≤ uniformAverage X/u := by
  rw [uniformProbability_eq_average_indicator]
  calc
    _ ≤ uniformAverage (fun a => X a/u) := by
      apply uniformAverage_mono
      intro a
      split_ifs with h
      · exact (le_div_iff₀ hu).mpr (by simpa using h)
      · exact div_nonneg (hX a) hu.le
    _ = _ := by
      simp_rw [div_eq_mul_inv]
      exact uniformAverage_mul_right _ _

/-- Expected fourth moment alone controls the perturbation parameter, without
requiring the manuscript's stronger variance calculation. -/
theorem fourthAggregate_markov {ι ζ : Type*} [Fintype ι] [Fintype ζ]
    [Nonempty ι] (masks : ζ → ι → Bool) (hcard : Fintype.card ζ = Fintype.card ι)
    {u : ℝ} (hu : 0<u) :
    uniformProbability (fun w : ι → Bool => u≤fourthAggregate masks w) ≤ 3/u := by
  have hm : (0:ℝ)<Fintype.card ι := by exact_mod_cast Fintype.card_pos
  calc
    _ ≤ uniformAverage (fourthAggregate masks)/u :=
      uniform_markov _ (fourthAggregate_nonneg masks) hu
    _ = (3-2/(Fintype.card ι:ℝ))/u := by rw [fourthAggregate_expectation masks hcard]
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith [div_nonneg (by norm_num : (0:ℝ)≤2) hm.le]) hu.le

/-- For vanishing γ, the bad event κ ≥ γ^(-1/2) has probability at most
3√γ. On its complement γκ < √γ, exactly what the perturbation proof needs. -/
theorem fourthAggregate_small_tail {ι ζ : Type*} [Fintype ι] [Fintype ζ]
    [Nonempty ι] (masks : ζ → ι → Bool) (hcard : Fintype.card ζ = Fintype.card ι)
    {γ : ℝ} (hγ : 0<γ) :
    uniformProbability (fun w : ι → Bool =>
      (Real.sqrt γ)⁻¹≤fourthAggregate masks w) ≤ 3*Real.sqrt γ := by
  have hs : 0<Real.sqrt γ := Real.sqrt_pos.mpr hγ
  have h := fourthAggregate_markov masks hcard (inv_pos.mpr hs)
  simpa only [div_inv_eq_mul] using h

#print axioms fourthAggregate_small_tail
end AiMath.Quantum
