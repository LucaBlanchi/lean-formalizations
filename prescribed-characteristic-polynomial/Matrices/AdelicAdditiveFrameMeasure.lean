module

public import Matrices.AdelicAdditiveFrameStab

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n a : ℕ}

abbrev frameHaar (K : Type*) [Field K] [NumberField K] (n a : ℕ) :=
  Measure.pi (fun _ : Fin a => adelicVectorHaar K n)

theorem frameCons_preserving (K : Type*) [Field K] [NumberField K] (n a : ℕ) :
    MeasurePreserving
      (fun z : AdelicVector K a × AdelicFrame K n a => fun j => Fin.cons (z.1 j) (z.2 j))
      ((adelicVectorHaar K a).prod (frameHaar K n a)) (frameHaar K (n+1) a) := by
  let μ := additiveAdeleHaar (𝓞 K) K
  have he : MeasurePreserving (fun z : AdeleRing (𝓞 K) K × AdelicVector K n => Fin.cons z.1 z.2)
      (μ.prod (adelicVectorHaar K n)) (adelicVectorHaar K (n+1)) := by
    have H := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
    convert H using 1 <;> try rfl
    funext z
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
      Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.zero_succAbove]
    rfl
  exact (measurePreserving_pi _ _ (fun _ : Fin a => he)).comp
    (measurePreserving_arrowProdEquivProdArrow _ _ (Fin a) (fun _ => μ)
      (fun _ => adelicVectorHaar K n)).symm

theorem frameAction_preserving (g : AdelicGL K n) (hg : g.val.det = 1) (a : ℕ) :
    MeasurePreserving (fun x : AdelicFrame K n a => fun j => adelicVectorAction g (x j))
      (frameHaar K n a) (frameHaar K n a) := by
  have he : GeneralLinearGroup.det g = 1 := Units.ext hg
  have ht : adelicImageVolume g⁻¹ = 1 := by
    apply (ENNReal.toReal_eq_toReal_iff' (adelicImageVolume_ne_top _) ENNReal.one_ne_top).mp
    change adelicAdditiveModule _ = _
    rw [adelicAdditiveModule_det,map_inv,he,inv_one,map_one,ENNReal.toReal_one]
  have hp : MeasurePreserving (adelicVectorAction g) (adelicVectorHaar K n) (adelicVectorHaar K n) :=
    ⟨(adelicVectorAction_continuous g).measurable,by rw [adelicVectorAction_map,ht,one_smul]⟩
  exact measurePreserving_pi _ _ (fun _ : Fin a => hp)

end
end Matrices
