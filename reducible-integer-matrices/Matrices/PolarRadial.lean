module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere

@[expose] public section


/-! Polar integration for nonnegative radial functions. -/
namespace Matrices
open MeasureTheory Set Metric
open scoped ENNReal

theorem lintegral_radial_density (d : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t : Ioi (0 : ℝ), f t ∂Measure.volumeIoiPow d) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ d) * f t := by
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _
    (measurable_subtype_coe.pow_const d |>.ennreal_ofReal) (g := fun t : Ioi (0 : ℝ) => f t) (hf.comp measurable_subtype_coe)]
  exact lintegral_subtype_comap measurableSet_Ioi (fun t : ℝ => ENNReal.ofReal (t ^ d) * f t)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

theorem lintegral_norm_addHaar (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f ‖x‖ ∂μ) = (Module.finrank ℝ E : ℝ≥0∞) * μ (ball 0 1) *
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (Module.finrank ℝ E - 1)) * f t := by
  calc
    _ = ∫⁻ x : ({0}ᶜ : Set E), f ‖x.val‖ ∂(μ.comap (↑)) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl (fun x => f ‖x‖),
        restrict_compl_singleton]
    _ = ∫⁻ x, f x.2 ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
      simpa using μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
        (Homeomorph.measurableEmbedding _) (f ∘ Subtype.val ∘ Prod.snd)
    _ = _ := by
      rw [lintegral_prod (fun x : sphere (0 : E) 1 × Ioi (0 : ℝ) => f x.2)
        (hf.comp (measurable_subtype_coe.comp measurable_snd)).aemeasurable]
      dsimp only
      rw [lintegral_const, Measure.toSphere_apply_univ, lintegral_radial_density _ hf, mul_comm]

end Matrices
