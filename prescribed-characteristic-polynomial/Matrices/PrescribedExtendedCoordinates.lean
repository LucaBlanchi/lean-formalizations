module

public import Matrices.PrescribedMixedBasis
public import Mathlib.LinearAlgebra.TensorProduct.Pi

@[expose] public section

namespace Matrices.Prescribed
open NumberField Matrix Module
open scoped TensorProduct
noncomputable section

variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] [DecidableEq ι] {a : ℕ}

abbrev PlaceVec (E : Type) [Field E] [NumberField E] (a : ℕ) :=
  MixedVec (RealPlaces E) (ComplexPlaces E) a

def coordPlaces (E : Type) [Field E] [NumberField E] (a : ℕ) :
    (Fin a → mixedEmbedding.mixedSpace E) ≃ₗ[ℝ] PlaceVec E a where
  toFun x := (fun w i => (x i).1 w,fun w i => (x i).2 w)
  invFun y := fun i => (fun w => y.1 w i, fun w => y.2 w i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def extendedCoordinates (u : (ι → ℚ) ≃ₗ[ℚ] (Fin a → E)) :
    (ι → ℝ) ≃ₗ[ℝ] PlaceVec E a :=
  (TensorProduct.piScalarRight ℚ ℝ ℝ ι).symm.trans <|
    (u.baseChange ℚ ℝ _ _).trans <|
    (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin a => E)).trans <|
    (LinearEquiv.piCongrRight (fun _ : Fin a => (archEquiv E).toLinearEquiv)).trans <|
    coordPlaces E a

theorem extendedCoordinates_rat (u : (ι → ℚ) ≃ₗ[ℚ] (Fin a → E)) (x : ι → ℚ) :
    extendedCoordinates u (fun i => (x i : ℝ)) =
      coordPlaces E a (fun i => mixedEmbedding E (u x i)) := by
  have he : (TensorProduct.piScalarRight ℚ ℝ ℝ ι).symm (fun i => (x i : ℝ)) =
      1 ⊗ₜ[ℚ] x := by
    apply (TensorProduct.piScalarRight ℚ ℝ ℝ ι).injective
    rw [LinearEquiv.apply_symm_apply]
    change _ = TensorProduct.piScalarRightHom ℚ ℝ ℝ ι (1 ⊗ₜ[ℚ] x)
    rw [TensorProduct.piScalarRightHom_tmul]
    funext i
    simp [Algebra.smul_def]
  simp only [extendedCoordinates,LinearEquiv.trans_apply,he,LinearEquiv.baseChange_tmul,
    TensorProduct.piRight_apply,TensorProduct.piRightHom_tmul]
  apply congrArg (coordPlaces E a)
  funext i
  exact (archEquiv_tmul E 1 _).trans (one_smul _ _)

def scaleMap (θ : E) (a : ℕ) : Module.End ℝ (PlaceVec E a) where
  toFun := mixedScale (mixedEmbedding E θ).1 (mixedEmbedding E θ).2
  map_add' x y := by
    apply Prod.ext <;> funext i <;> simp [mixedScale,smul_add]
  map_smul' c x := by
    apply Prod.ext <;> funext i <;> simp [mixedScale,smul_comm c]

theorem extendedCoordinates_mul (u : (ι → ℚ) ≃ₗ[ℚ] (Fin a → E))
    {B : Matrix ι ι ℚ} {θ : E} (hb : ∀ x,u (B *ᵥ x) = θ • u x) (v : ι → ℝ) :
    extendedCoordinates u ((B.map (algebraMap ℚ ℝ)) *ᵥ v) =
      mixedScale (mixedEmbedding E θ).1 (mixedEmbedding E θ).2 (extendedCoordinates u v) := by
  have hf : (extendedCoordinates u).toLinearMap.comp (B.map (algebraMap ℚ ℝ)).toLin' =
      (scaleMap θ a).comp (extendedCoordinates u).toLinearMap := by
    apply (Pi.basisFun ℝ ι).ext
    intro i
    have he : Pi.basisFun ℝ ι i = (fun j => ((Pi.basisFun ℚ ι i j : ℚ) : ℝ)) := by
      ext j; by_cases h : j = i <;> simp [Pi.basisFun_apply,h]
    have hm (x : ι → ℚ) : (B.map (algebraMap ℚ ℝ)) *ᵥ (fun j => (x j : ℝ)) =
        fun i => ((B *ᵥ x) i : ℝ) := by
      ext j; simp [Matrix.mulVec,dotProduct]
    rw [he]
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,Matrix.toLin'_apply,hm,
      extendedCoordinates_rat,hb]
    apply Prod.ext <;> funext w j <;> simp [coordPlaces,scaleMap,mixedScale]
  exact DFunLike.congr_fun hf v

end
end Matrices.Prescribed
