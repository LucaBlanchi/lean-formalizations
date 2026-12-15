module

public import Matrices.PolarDirectional
public import Matrices.OrthogonalVolume
public import Matrices.MixedUncurry

@[expose] public section


/-! First-column recursion for the QR Jacobian. -/
namespace Matrices
open MeasureTheory Submodule Metric Set Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {k : ℕ}

theorem volume_preserving_cons :
    MeasurePreserving (fun p : E × (Fin k → E) => (Fin.cons p.1 p.2 : Fin (k+1) → E)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => E) 0
  have he : (fun p : E × (Fin k → E) => (Fin.cons p.1 p.2 : Fin (k+1) → E)) = e.symm := by
    funext p
    exact (Fin.insertNth_zero' p.1 p.2).symm
  rw [he]
  exact (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => E) 0).symm _

theorem lintegral_orthogonal_columns (P : Submodule ℝ E)
    {G : (Fin k → E) → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ v, G v) = ∫⁻ t : Fin k → P, ∫⁻ w : Fin k → Pᗮ,
      G (fun j => (t j : E) + (w j : E)) := by
  let g := fun z : Fin k → P × Pᗮ => G (fun j => ((z j).1 : E) + ((z j).2 : E))
  have hg : Measurable g := hG.comp (Measurable.of_eval fun j =>
    (measurable_subtype_coe.comp (measurable_pi_apply j).fst).add
      (measurable_subtype_coe.comp (measurable_pi_apply j).snd))
  have hm := volume_preserving_pi (α' := fun _ : Fin k => E) (β' := fun _ => P × Pᗮ)
    (fun _ => orthogonal_measurePreserving P)
  calc
    _ = ∫⁻ z, g z := by
      rw [← hm.lintegral_comp hg]
      apply lintegral_congr
      intro v
      exact congrArg G (funext fun j => (P.starProjection_add_starProjection_orthogonal (v j)).symm)
    _ = _ := lintegral_mixed_iterated (fun _ => (volume : Measure P))
      (fun _ => (volume : Measure Pᗮ)) hg

theorem qr_column_step [Nontrivial E] {F : (Fin (k+1) → E) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ v, F v) = ∫⁻ u : sphere (0 : E) 1,
      (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a ^ (finrank ℝ E - 1)) *
        ∫⁻ t : Fin k → ℝ ∙ u.val, ∫⁻ w : Fin k → (ℝ ∙ u.val)ᗮ,
          F (Fin.cons (a • u.val) (fun j => (t j : E) + (w j : E))))
      ∂(volume : Measure E).toSphere := by
  let g := fun p : E × (Fin k → E) => F (Fin.cons p.1 p.2)
  have hg : Measurable g := hF.comp volume_preserving_cons.measurable
  calc
    _ = ∫⁻ p, g p := (volume_preserving_cons.lintegral_comp hF).symm
    _ = _ := by
      rw [Measure.volume_eq_prod, lintegral_prod g hg.aemeasurable,
        lintegral_polar_addHaar volume (hg.lintegral_prod_right' (ν := volume))]
      apply lintegral_congr
      intro u
      apply lintegral_congr
      intro a
      exact congrArg (_ * ·) (lintegral_orthogonal_columns (ℝ ∙ u.val)
        (G := fun v => g (a • u.val, v)) (hg.comp measurable_prodMk_left))

end Matrices
