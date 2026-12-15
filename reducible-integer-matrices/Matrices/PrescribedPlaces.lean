module

public import Matrices.PrescribedExtendedCoordinates
public import Matrices.PrescribedRealizationBound

@[expose] public section

namespace Matrices.Prescribed
open NumberField Matrix Module MeasureTheory
noncomputable section

variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] [DecidableEq ι] {a : ℕ}

def placesMap (h : ArchPlacesGL E a) : Module.End ℝ (PlaceVec E a) where
  toFun := mixedAct h
  map_add' x y := by
    apply Prod.ext <;> funext i <;> simp [mixedAct,Matrix.mulVec_add]
  map_smul' c x := by
    apply Prod.ext <;> funext i <;> simp [mixedAct,Matrix.mulVec_smul]

def placeMatrix (u : (ι → ℚ) ≃ₗ[ℚ] (Fin a → E)) (h : ArchPlacesGL E a) : Matrix ι ι ℝ :=
  LinearMap.toMatrix' ((extendedCoordinates u).symm.toLinearMap ∘ₗ placesMap h ∘ₗ
    (extendedCoordinates u).toLinearMap)

theorem placeMatrix_apply (u : (ι → ℚ) ≃ₗ[ℚ] (Fin a → E)) (h : ArchPlacesGL E a) (x : ι → ℝ) :
    extendedCoordinates u (placeMatrix u h *ᵥ x) = mixedAct h (extendedCoordinates u x) := by
  rw [placeMatrix,LinearMap.toMatrix'_mulVec,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rfl

theorem placeMatrix_mul (u : (ι → ℚ) ≃ₗ[ℚ] (Fin a → E)) (h k : ArchPlacesGL E a) :
    placeMatrix u (h*k) = placeMatrix u h * placeMatrix u k := by
  apply Matrix.mulVec_injective
  funext x
  apply (extendedCoordinates u).injective
  rw [← Matrix.mulVec_mulVec,placeMatrix_apply,placeMatrix_apply,placeMatrix_apply]
  apply Prod.ext <;> funext i <;> simp [mixedAct,Matrix.mulVec_mulVec]

theorem placeMatrix_one (u : (ι → ℚ) ≃ₗ[ℚ] (Fin a → E)) : placeMatrix u 1 = 1 := by
  apply Matrix.mulVec_injective
  funext x
  apply (extendedCoordinates u).injective
  rw [placeMatrix_apply,Matrix.one_mulVec]
  apply Prod.ext <;> funext i <;> simp [mixedAct]

theorem placeMatrix_regular (u : (ι → ℚ) ≃ₗ[ℚ] (Fin a → E)) (h : ArchPlacesGL E a) :
    (placeMatrix u h).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero,← isUnit_iff_isUnit_det]
  apply isUnit_of_mul_isUnit_left (y := placeMatrix u h⁻¹)
  rw [← placeMatrix_mul,mul_inv_cancel,placeMatrix_one]
  exact isUnit_one

theorem continuous_placeMatrix (u : (ι → ℚ) ≃ₗ[ℚ] (Fin a → E)) :
    Continuous (placeMatrix u) := by
  have hh (x : PlaceVec E a) : Continuous (fun h : ArchPlacesGL E a => mixedAct h x) := by
    refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun j => ?_)
    · exact (Units.continuous_val.comp ((continuous_apply i).comp continuous_fst)).matrix_mulVec
        continuous_const
    exact (Units.continuous_val.comp ((continuous_apply j).comp continuous_snd)).matrix_mulVec
      continuous_const
  refine continuous_matrix fun i j => ?_
  simp only [placeMatrix,LinearMap.toMatrix'_apply,LinearMap.comp_apply]
  exact (continuous_apply i).comp
    ((extendedCoordinates u).symm.toLinearMap.continuous_of_finiteDimensional.comp (hh _))

theorem placeMatrix_comm (u : (ι → ℚ) ≃ₗ[ℚ] (Fin a → E))
    {B : Matrix ι ι ℚ} {θ : E} (hb : ∀ x,u (B *ᵥ x) = θ • u x) (h : ArchPlacesGL E a) :
    placeMatrix u h * B.map (algebraMap ℚ ℝ) = B.map (algebraMap ℚ ℝ) * placeMatrix u h := by
  apply Matrix.mulVec_injective
  funext x
  apply (extendedCoordinates u).injective
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,placeMatrix_apply,
    extendedCoordinates_mul u hb,extendedCoordinates_mul u hb,placeMatrix_apply]
  apply Prod.ext <;> funext i <;> simp [mixedScale,mixedAct,Matrix.mulVec_smul]

def placeCentral (u : (ι → ℚ) ≃ₗ[ℚ] (Fin a → E))
    {B : Matrix ι ι ℚ} {θ : E} (hb : ∀ x,u (B *ᵥ x) = θ • u x) :
    Central (B.map (algebraMap ℚ ℝ)) (ArchPlacesGL E a) where
  act := placeMatrix u
  meas := (continuous_placeMatrix u).measurable
  regular := placeMatrix_regular u
  comm := placeMatrix_comm u hb

end
end Matrices.Prescribed
