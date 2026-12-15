module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section


open MeasureTheory
open scoped ENNReal
namespace Matrices

/-- Eliminate a block after fixing the variables of smaller separation. -/
theorem eliminate_block {E ι : Type*} [MeasurableSpace E] [Countable ι]
    (μ : Measure E) (g : ι → E → ℝ≥0∞) (hg : ∀ i, Measurable (g i))
    {C : ℝ≥0∞} (he : (∫⁻ x, ∑' i, g i x ∂μ) = C) (w : ℝ≥0∞) :
    (∫⁻ x, ∑' i, w * g i x ∂μ) = w * C := by
  simp_rw [ENNReal.tsum_mul_left]
  rw [lintegral_const_mul w (Measurable.tsum hg), he]

theorem eliminate_block_sum {E ι : Type*} [MeasurableSpace E] [Countable ι]
    (μ : Measure E) (g : ι → E → ℝ≥0∞) (hg : ∀ i, Measurable (g i))
    {C : ℝ≥0∞} (he : (∫⁻ x, ∑' i, g i x ∂μ) = C) (w : ℝ≥0∞) :
    (∑' i, ∫⁻ x, w * g i x ∂μ) = w * C := by
  rw [← lintegral_tsum (f := fun i x => w * g i x) (fun i => ((measurable_const : Measurable (fun _ : E => w)).mul (hg i)).aemeasurable)]
  exact eliminate_block μ g hg he w
end Matrices
