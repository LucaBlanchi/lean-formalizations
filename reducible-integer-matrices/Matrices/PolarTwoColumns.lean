module

public import Matrices.PolarComplement

@[expose] public section


/-! The two-column polar formula with directions retained. -/
namespace Matrices
open MeasureTheory Submodule Metric Set Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem lintegral_polar_after_unit (hd : 2 ≤ finrank ℝ E) (u : sphere (0 : E) 1)
    {G : E → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ y, G y) = ∫⁻ p : ℝ ∙ u.val, ∫⁻ v : sphere (0 : (ℝ ∙ u.val)ᗮ) 1,
      (∫⁻ b in Ioi (0 : ℝ), ENNReal.ofReal (b ^ (finrank ℝ E - 2)) *
        G ((p : E) + b • (v.val : E))) ∂(volume : Measure (ℝ ∙ u.val)ᗮ).toSphere := by
  have he := (ℝ ∙ u.val).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (ne_zero_of_mem_unit_sphere u)] at he
  have : Nontrivial (ℝ ∙ u.val)ᗮ := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [lintegral_polar_complement (ℝ ∙ u.val) hG,
    show finrank ℝ (ℝ ∙ u.val)ᗮ - 1 = finrank ℝ E - 2 by omega]

theorem lintegral_polar_two_columns (hd : 2 ≤ finrank ℝ E)
    {F : E × E → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z) = ∫⁻ u : sphere (0 : E) 1,
      (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a ^ (finrank ℝ E - 1)) *
        ∫⁻ p : ℝ ∙ u.val, ∫⁻ v : sphere (0 : (ℝ ∙ u.val)ᗮ) 1,
          (∫⁻ b in Ioi (0 : ℝ), ENNReal.ofReal (b ^ (finrank ℝ E - 2)) *
            F (a • u.val, (p : E) + b • (v.val : E)))
          ∂(volume : Measure (ℝ ∙ u.val)ᗮ).toSphere) ∂(volume : Measure E).toSphere := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hg : Measurable (fun x => ∫⁻ y, F (x,y)) := hF.lintegral_prod_right'
  rw [Measure.volume_eq_prod, lintegral_prod F hF.aemeasurable, lintegral_polar_addHaar volume hg]
  apply lintegral_congr
  intro u
  apply lintegral_congr
  intro a
  exact congrArg (_ * ·) (lintegral_polar_after_unit hd u (G := fun y => F (a • u.val, y))
    (hF.comp measurable_prodMk_left))

end Matrices
