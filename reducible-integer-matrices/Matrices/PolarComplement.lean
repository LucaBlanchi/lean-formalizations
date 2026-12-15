module

public import Matrices.OrthogonalVolume
public import Matrices.PolarDirectional

@[expose] public section


/-! Polar integration in the orthogonal complement of the preceding columns. -/
namespace Matrices
open MeasureTheory Submodule Metric Set Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : Submodule ℝ E) {F : E → ℝ≥0∞}

theorem lintegral_orthogonal_split (hF : Measurable F) :
    (∫⁻ x, F x) = ∫⁻ p : P, ∫⁻ y : Pᗮ, F ((p : E) + (y : E)) := by
  let g := fun z : P × Pᗮ => F ((z.1 : E) + (z.2 : E))
  have hg : Measurable g := hF.comp
    ((measurable_subtype_coe.comp measurable_fst).add (measurable_subtype_coe.comp measurable_snd))
  calc
    _ = ∫⁻ z, g z := by
      rw [← (orthogonal_measurePreserving P).lintegral_comp hg]
      apply lintegral_congr
      intro x
      exact congrArg F (P.starProjection_add_starProjection_orthogonal x).symm
    _ = _ := lintegral_prod g hg.aemeasurable

theorem lintegral_polar_complement [Nontrivial Pᗮ] (hF : Measurable F) :
    (∫⁻ x, F x) = ∫⁻ p : P, ∫⁻ u : sphere (0 : Pᗮ) 1,
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (finrank ℝ Pᗮ - 1)) *
        F ((p : E) + t • (u.val : E))) ∂(volume : Measure Pᗮ).toSphere := by
  rw [lintegral_orthogonal_split P hF]
  apply lintegral_congr
  intro p
  exact lintegral_polar_addHaar volume (F := fun y : Pᗮ => F ((p : E) + (y : E)))
    (hF.comp (measurable_const.add measurable_subtype_coe))

end Matrices
