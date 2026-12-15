module

public import Matrices.AdelicAdditiveFrameMeasure

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n a : ℕ}

theorem frameCons_measurable (K : Type*) [Field K] [NumberField K] (n a : ℕ) :
    Measurable (fun z : AdelicVector K n × AdelicFrame K n a => Fin.cons z.1 z.2 :
      AdelicVector K n × AdelicFrame K n a → AdelicFrame K n (a+1)) := by
  apply Measurable.of_eval
  intro i
  cases i using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
  · exact measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

theorem frameFibre_integral (s : AdelicGL K (n+1)) (hdet : s.val.det = 1)
    {f : AdelicFrame K (n+1) (a+1) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ Z, frameFibre s f Z ∂frameHaar K n a) =
      ∫⁻ W, f (Fin.cons (centralizerCol s) W) ∂frameHaar K (n+1) a := by
  let F (W : AdelicFrame K (n+1) a) := f (Fin.cons (centralizerCol s) W)
  have hF : Measurable F := hf.comp ((frameCons_measurable K (n+1) a).comp
    (measurable_const.prodMk measurable_id'))
  have hp := (frameAction_preserving s hdet a).comp (frameCons_preserving K n a)
  refine Eq.trans ?_ (hp.lintegral_comp hF)
  erw [lintegral_prod_symm _ (hF.comp hp.measurable).aemeasurable]
  rfl

theorem frameFirst_integral {f : AdelicFrame K n (a+1) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, ∫⁻ W, f (Fin.cons x W) ∂frameHaar K n a ∂adelicVectorHaar K n) =
      ∫⁻ X, f X ∂frameHaar K n (a+1) := by
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (a+1) => adelicVectorHaar K n) 0).symm
  refine Eq.trans ?_ (he.lintegral_comp hf)
  erw [lintegral_prod _ (hf.comp he.measurable).aemeasurable]
  simp only [Function.comp_apply,MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv,Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.zero_succAbove]
  rfl

end
end Matrices
