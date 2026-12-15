module

public import Matrices.AdelicAdditiveFrameMatrix

@[expose] public section

namespace Matrices
open NumberField Matrix MeasureTheory
open scoped ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n a : ℕ}

theorem frameLeft_preserving (g : AdelicGL K n) (a : ℕ) :
    MeasurePreserving (fun x : AdelicFrame K n a => fun j => adelicVectorAction g (x j))
      (frameHaar K n a) (adelicImageVolume g⁻¹ ^ a • frameHaar K n a) := by
  let ν := adelicVectorHaar K n
  let c := adelicImageVolume g⁻¹
  have hc : SigmaFinite (c • ν) := additive_scaled_sigmaFinite ν c (adelicImageVolume_ne_top _)
  have he : MeasurePreserving (adelicVectorAction g) ν (c • ν) :=
    ⟨(adelicVectorAction_continuous _).measurable,adelicVectorAction_map g⟩
  have H := measurePreserving_pi _ _ (fun _ : Fin a => he)
  rw [additive_pi_scale,Fintype.card_fin] at H
  exact H

theorem rect_scale_lintegral (g : AdelicGL K n) (h : AdelicGL K a)
    {f : RectAdelic K n a → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ X, f (g.val * X * h.inv) ∂rectHaar K n a) =
      adelicImageVolume g⁻¹ ^ a * adelicImageVolume h ^ n *
        ∫⁻ Y, f Y ∂rectHaar K n a := by
  let L (x : AdelicFrame K n a) := fun j => adelicVectorAction g (x j)
  let F (Z : AdelicFrame K n a) := f (frameRect Z)
  have hF : Measurable F := hf.comp (frameRect_preserving K n a).measurable
  have hr := frameRight_preserving h n
  have hl := frameLeft_preserving g a
  have hm : Measurable (fun X : RectAdelic K n a => f (g.val * X * h.inv)) := by
    apply hf.comp
    apply Measurable.of_eval_matrix
    intro i j
    simp only [Matrix.mul_apply]
    apply Finset.measurable_sum
    intro k _
    apply Measurable.mul _ measurable_const
    exact Finset.measurable_sum _ fun _ _ => measurable_const.mul Matrix.measurable_apply
  have he (Z : AdelicFrame K n a) : g.val * frameRect Z * h.inv = frameRect (frameRight h (L Z)) := by
    ext i j : 1
    change (∑ k, (∑ l, g.val i l * Z k l) * h.inv k j) =
      ∑ k, h.inv k j * (∑ l, g.val i l * Z k l)
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [← (frameRect_preserving K n a).lintegral_comp hm]
  simp_rw [he]
  have hm' : Measurable (fun Z => F (frameRight h Z)) := hF.comp hr.measurable
  change (∫⁻ Z, F (frameRight h (L Z)) ∂frameHaar K n a) = _
  erw [hl.lintegral_comp hm',lintegral_smul_measure,smul_eq_mul,hr.lintegral_comp hF,
    lintegral_smul_measure,smul_eq_mul,mul_assoc]
  exact congrArg (_ * ·) (congrArg (_ * ·) ((frameRect_preserving K n a).lintegral_comp hf))

end
end Matrices
