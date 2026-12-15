module

public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section


open MeasureTheory
open scoped ENNReal

namespace Matrices

/-- Integrating out a fibre of constant mass leaves that mass times the
integral of the weight on the base. -/
theorem reverse_average {E P : Type*} [MeasurableSpace E] [MeasurableSpace P]
    (μ : Measure E) (ν : Measure P) [SFinite ν]
    {h : E → ℝ≥0∞} {g : E × P → ℝ≥0∞} {C : ℝ≥0∞}
    (hh : Measurable h) (hg : Measurable g)
    (hC : ∀ x, (∫⁻ y, g (x, y) ∂ν) = C) :
    (∫⁻ z, h z.1 * g z ∂(μ.prod ν)) = C * ∫⁻ x, h x ∂μ := by
  rw [lintegral_prod (fun z : E × P => h z.1 * g z) ((hh.comp measurable_fst).mul hg).aemeasurable, mul_comm C,
    ← lintegral_mul_const C hh]
  refine lintegral_congr fun x => ?_
  have hslice : Measurable (fun y => g (x, y)) :=
    hg.comp (measurable_const.prodMk measurable_id)
  exact (lintegral_const_mul (h x) hslice).trans (congrArg (h x * ·) (hC x))

end Matrices
