module

public import Matrices.BlockUnipotentDiagonal
public import Matrices.BlockUnipotentMap

@[expose] public section
namespace Matrices
open Matrix
noncomputable section
variable {r : ℕ} (m : Fin r → ℕ) {R S : Type*} [CommRing R] [CommRing S]
theorem unipotentDiagonalConj_map (f : R →+* S) (d : Prescribed.BlockGL m R) (u : blockUnipotent m R) :
    unipotentMap m f (unipotentDiagonalConj m d u) =
      unipotentDiagonalConj m (fun i => GeneralLinearGroup.map f (d i)) (unipotentMap m f u) := by
  rw [unipotentDiagonalConj,unipotentMap_fromCoords,unipotentDiagonalConj]
  congr 1
  funext a
  rw [Matrix.map_mul,Matrix.map_mul]
  rfl

theorem unipotentDiagonalConj_inv (d : Prescribed.BlockGL m R) (u : blockUnipotent m R) :
    unipotentDiagonalConj m d⁻¹ (unipotentDiagonalConj m d u) = u := by
  apply Subtype.ext
  rw [unipotentDiagonalConj_actual,unipotentDiagonalConj_actual,map_inv,inv_inv]
  simp [mul_assoc]

theorem unipotentDiagonalConj_one (d : Prescribed.BlockGL m R) :
    unipotentDiagonalConj m d 1 = 1 := by
  apply Subtype.ext
  rw [unipotentDiagonalConj_actual,OneMemClass.coe_one,mul_one,inv_mul_cancel]

theorem unipotentDiagonalConj_mul (d : Prescribed.BlockGL m R) (u v : blockUnipotent m R) :
    unipotentDiagonalConj m d (u*v) = unipotentDiagonalConj m d u * unipotentDiagonalConj m d v := by
  apply Subtype.ext
  rw [unipotentDiagonalConj_actual,Subgroup.coe_mul,Subgroup.coe_mul,
    unipotentDiagonalConj_actual,unipotentDiagonalConj_actual]
  simp only [mul_assoc,mul_inv_cancel_left]
end
end Matrices
