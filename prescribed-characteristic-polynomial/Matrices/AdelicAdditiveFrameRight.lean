module

public import Matrices.AdelicAdditiveFrameSum
public import Matrices.AdelicAdditiveFrameMeasure
public import Matrices.AdelicAdditiveJoin

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n a : ℕ}

def frameDual (g : AdelicGL K a) : AdelicGL K a :=
  ⟨g.invᵀ,g.valᵀ,by rw [← transpose_mul,g.val_inv,transpose_one],
    by rw [← transpose_mul,g.inv_val,transpose_one]⟩

def frameRight (g : AdelicGL K a) (Z : AdelicFrame K n a) : AdelicFrame K n a :=
  fun j i => (adelicVectorAction (frameDual g) (fun k => Z k i)) j

theorem frameDual_volume (g : AdelicGL K a) :
    adelicImageVolume (frameDual g)⁻¹ = adelicImageVolume g := by
  apply (ENNReal.toReal_eq_toReal_iff' (adelicImageVolume_ne_top _) (adelicImageVolume_ne_top _)).mp
  change adelicAdditiveModule _ = adelicAdditiveModule _
  have he : GeneralLinearGroup.det (frameDual g)⁻¹ = GeneralLinearGroup.det g :=
    Units.ext (Matrix.det_transpose _)
  rw [adelicAdditiveModule_det,adelicAdditiveModule_det g,he]

theorem frameRight_preserving (g : AdelicGL K a) (n : ℕ) :
    MeasurePreserving (frameRight (n:=n) g) (frameHaar K n a)
      (adelicImageVolume g ^ n • frameHaar K n a) := by
  let μ := additiveAdeleHaar (𝓞 K) K
  let ν := adelicVectorHaar K a
  let c := adelicImageVolume g
  have hc : SigmaFinite (c • ν) := additive_scaled_sigmaFinite ν c (adelicImageVolume_ne_top g)
  have he : MeasurePreserving (adelicVectorAction (frameDual g)) ν (c • ν) :=
    ⟨(adelicVectorAction_continuous _).measurable,by
      unfold ν c
      rw [adelicVectorAction_map,frameDual_volume]⟩
  have H := (measurePreserving_pi _ _ (fun _ : Fin n => he)).comp
    (additive_transpose (Fin a) (Fin n) μ)
  rw [additive_pi_scale,Fintype.card_fin] at H
  have h := additive_transpose (Fin n) (Fin a) μ
  have h' : MeasurePreserving (fun x : AdelicFrame K a n => fun i j => x j i)
      (c^n • frameHaar K a n) (c^n • frameHaar K n a) :=
    ⟨h.measurable,by rw [Measure.map_smul _ h.measurable.aemeasurable];exact congrArg (c^n • ·) h.map_eq⟩
  exact h'.comp H

end
end Matrices
