module

public import Matrices.AdelicUnipotentCell

@[expose] public section
namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace Matrix MeasureTheory
open scoped Classical ENNReal
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {n a : ℕ}
theorem principalVector_preserving (g : GL (Fin n) K) :
    MeasurePreserving (adelicVectorAction (principalGLMap (𝓞 K) K n g))
      (adelicVectorHaar K n) (adelicVectorHaar K n) := by
  refine ⟨(adelicVectorAction_continuous _).measurable,?_⟩
  rw [adelicVectorAction_map,←map_inv,adelicImageVolume_of_diagonal _ ⟨g⁻¹,rfl⟩,one_smul]
theorem rect_principal_left (g : GL (Fin n) K) :
    MeasurePreserving (fun X : RectAdelic K n a =>
      (principalGLMap (𝓞 K) K n g).val * X) (rectHaar K n a) (rectHaar K n a) := by
  let μ := additiveAdeleHaar (𝓞 K) K
  have ht := additive_transpose (Fin n) (Fin a) μ
  have hb := additive_transpose (Fin a) (Fin n) μ
  have hm := measurePreserving_pi _ _ (fun _ : Fin a => principalVector_preserving g)
  exact hb.comp (hm.comp ht)
theorem rect_principal_right (g : GL (Fin a) K) :
    MeasurePreserving (fun X : RectAdelic K n a =>
      X * (principalGLMap (𝓞 K) K a g).val) (rectHaar K n a) (rectHaar K n a) := by
  let gt : GL (Fin a) K := ⟨g.valᵀ,g.invᵀ,
    by rw [←transpose_mul,g.inv_val,transpose_one],
    by rw [←transpose_mul,g.val_inv,transpose_one]⟩
  have hm := measurePreserving_pi _ _ (fun _ : Fin n => principalVector_preserving gt)
  have he : (fun X : RectAdelic K n a => X * (principalGLMap (𝓞 K) K a g).val) =
      (fun X : RectAdelic K n a => fun i => adelicVectorAction (principalGLMap (𝓞 K) K a gt) (X i)) := by
    funext X
    apply Matrix.ext
    intro i j
    change (∑ k, X i k * algebraMap K (AdeleRing (𝓞 K) K) (g.val k j)) =
      ∑ k, algebraMap K (AdeleRing (𝓞 K) K) (g.val k j) * X i k
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  exact hm
theorem rect_principal_transport (g : GL (Fin n) K) (h : GL (Fin a) K) :
    MeasurePreserving (fun X : RectAdelic K n a =>
      (principalGLMap (𝓞 K) K n g).val * X * (principalGLMap (𝓞 K) K a h).val)
      (rectHaar K n a) (rectHaar K n a) :=
  (rect_principal_right h).comp (rect_principal_left g)
end
end Matrices
