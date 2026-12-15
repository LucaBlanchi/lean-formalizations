module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

@[expose] public section


open MeasureTheory
open scoped ENNReal

namespace Matrices

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- One real block together with its discrete summation index. -/
noncomputable def blockMeasure (Z : Type*) [MeasurableSpace Z] : Measure (X × Z) :=
  μ.prod Measure.count

variable {Z : Type*} [MeasurableSpace Z] [Countable Z] [MeasurableSingletonClass Z]
    {g : X × Z → ℝ≥0∞}

instance blockMeasure_sigmaFinite [SigmaFinite μ] : SigmaFinite (blockMeasure μ Z) := by
  unfold blockMeasure
  infer_instance

theorem blockMeasure_lintegral (hg : Measurable g) :
    (∫⁻ p, g p ∂blockMeasure μ Z) = ∫⁻ x, ∑' z, g (x, z) ∂μ := by
  unfold blockMeasure
  rw [lintegral_prod g hg.aemeasurable]
  simp only [lintegral_count]

theorem blockMeasure_lintegral_symm [SigmaFinite μ] (hg : Measurable g) :
    (∫⁻ p, g p ∂blockMeasure μ Z) = ∑' z, ∫⁻ x, g (x, z) ∂μ := by
  unfold blockMeasure
  rw [lintegral_prod_symm g hg.aemeasurable, lintegral_count]

end Matrices
