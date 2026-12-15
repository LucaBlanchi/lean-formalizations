module

public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section


open MeasureTheory
open scoped ENNReal
namespace Matrices

/-- Two constant families of section integrals give the same total mass.
The measures may be restrictions to fundamental cells. -/
theorem double_average {E P : Type*} [MeasurableSpace E] [MeasurableSpace P]
    {μ : Measure E} {ν : Measure P} [SFinite μ] [SFinite ν]
    {g : E × P → ℝ≥0∞} {A B : ℝ≥0∞} (hg : Measurable g)
    (hA : ∀ w, (∫⁻ x, g (x, w) ∂μ) = A)
    (hB : ∀ x, (∫⁻ w, g (x, w) ∂ν) = B) :
    ν Set.univ * A = μ Set.univ * B := by
  calc
    _ = ∫⁻ z, g z ∂μ.prod ν := by
      rw [lintegral_prod_symm g hg.aemeasurable]
      simp only [hA, lintegral_const, mul_comm]
    _ = _ := by
      rw [lintegral_prod g hg.aemeasurable]
      simp only [hB, lintegral_const, mul_comm]

end Matrices
