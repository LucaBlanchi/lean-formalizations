module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Tactic

@[expose] public section

namespace Matrices
open Set MeasureTheory
open scoped ENNReal
noncomputable section

variable {E : Type*} [AddGroup E] [Fintype E] [MeasurableSpace E]
    [MeasurableSingletonClass E] [MeasurableAdd E] (μ : Measure E)
    [μ.IsAddLeftInvariant] (hμ : μ univ = 1)

include hμ

 theorem finite_invariant_singleton (x : E) :
    μ {x} = (Fintype.card E : ℝ≥0∞)⁻¹ := by
  have hs (y : E) : μ {y} = μ {0} := by
    rw [← measure_preimage_add μ y {y}]
    congr 1
    ext z
    simp
  have hh : (Fintype.card E : ℝ≥0∞) * μ {0} = 1 := by
    calc
      _ = ∑ y : E, μ {y} := by simp [hs]
      _ = μ (univ : Set E) := by simp
      _ = 1 := hμ
  have h0 : (Fintype.card E : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht : (Fintype.card E : ℝ≥0∞) ≠ ∞ := by finiteness
  rw [hs]
  apply (ENNReal.mul_left_inj h0 ht).mp
  rw [mul_comm (μ {0}),hh,ENNReal.inv_mul_cancel h0 ht]

 theorem finite_invariant_finset (S : Finset E) :
    μ (S : Set E) = (S.card : ℝ≥0∞) * (Fintype.card E : ℝ≥0∞)⁻¹ := by
  rw [← sum_measure_singleton]
  simp only [finite_invariant_singleton μ hμ,Finset.sum_const,nsmul_eq_mul]

end
end Matrices
