module

public import Matrices.AdelicAdditiveDet
public import Mathlib.MeasureTheory.Group.LIntegral

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem adelicVectorAction_map (g : AdelicGL K n) :
    (adelicVectorHaar K n).map (adelicVectorAction g) =
      adelicImageVolume g⁻¹ • adelicVectorHaar K n := by
  ext s hs
  rw [Measure.map_apply (adelicVectorAction_continuous g).measurable hs,Measure.smul_apply]
  have he : adelicVectorAction g ⁻¹' s = adelicVectorAction g⁻¹ '' s :=
    ((adelicVectorAction g).symm.toEquiv.image_eq_preimage_symm _).symm
  rw [he,adelicImageVolume_scale]
  rfl

theorem adelicVectorAction_ae (g : AdelicGL K n) {p : AdelicVector K n → Prop}
    (h : ∀ᵐ x ∂adelicVectorHaar K n, p x) :
    ∀ᵐ x ∂adelicVectorHaar K n, p (adelicVectorAction g x) := by
  apply ae_of_ae_map (adelicVectorAction_continuous g).measurable.aemeasurable
  rw [adelicVectorAction_map]
  exact Measure.ae_smul_measure h _

theorem adelicVectorAction_lintegral (g : AdelicGL K n)
    {f : AdelicVector K n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, adelicImageVolume g * f (adelicVectorAction g x) ∂adelicVectorHaar K n) =
      ∫⁻ x, f x ∂adelicVectorHaar K n := by
  have h : Measurable (fun x => f (adelicVectorAction g x)) := hf.comp (adelicVectorAction_continuous g).measurable
  rw [lintegral_const_mul _ h,
    ← lintegral_map hf (adelicVectorAction_continuous g).measurable,adelicVectorAction_map,
    lintegral_smul_measure,smul_eq_mul,← mul_assoc,← adelicImageVolume_mul,mul_inv_cancel,
    adelicImageVolume_one,one_mul]

end
end Matrices
