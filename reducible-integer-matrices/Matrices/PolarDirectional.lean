module

public import Matrices.PolarRadial

@[expose] public section


/-! Polar integration retaining the direction of a nonzero column. -/
namespace Matrices
open MeasureTheory Set Metric
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

theorem lintegral_polar_addHaar (μ : Measure E) [μ.IsAddHaarMeasure]
    {F : E → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x ∂μ) = ∫⁻ u : sphere (0 : E) 1,
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (Module.finrank ℝ E - 1)) * F (t • u.val))
      ∂μ.toSphere := by
  let g := fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => F (p.2.val • p.1.val)
  have hg : Measurable g := hF.comp
    ((measurable_subtype_coe.comp measurable_snd).smul (measurable_subtype_coe.comp measurable_fst))
  calc
    _ = ∫⁻ x : ({0}ᶜ : Set E), F x.val ∂(μ.comap (↑)) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
    _ = ∫⁻ x, g x ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
      have h := μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
        (Homeomorph.measurableEmbedding _) (F ∘ Subtype.val ∘ (homeomorphUnitSphereProd E).symm)
      simpa only [Function.comp_apply, Homeomorph.symm_apply_apply,
        homeomorphUnitSphereProd_symm_apply_coe, g] using h
    _ = _ := by
      rw [lintegral_prod g hg.aemeasurable]
      apply lintegral_congr
      intro u
      exact lintegral_radial_density _ (f := fun t => F (t • u.val))
        (hF.comp (measurable_id.smul measurable_const))

end Matrices
