module

public import Matrices.BlockUnipotentCoordinates
public import Matrices.PrescribedParSplit

@[expose] public section
namespace Matrices
open Matrix
noncomputable section
variable {r : ℕ} (m : Fin r → ℕ) {R : Type*} [CommRing R]
theorem blockDiagonal_left_general (D : ∀ i,Matrix (Fin (m i)) (Fin (m i)) R) (A : BlockMat m R) :
    blockDiagonal' D * flattenBlock A = flattenBlock (fun i j => D i * A i j) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.mul_apply,Fintype.sum_sigma,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [flattenBlock,Matrix.mul_apply]
  · intro l _ hl
    simp [blockDiagonal'_apply_ne D _ _ hl.symm]
theorem blockDiagonal_right_general (D : ∀ i,Matrix (Fin (m i)) (Fin (m i)) R) (A : BlockMat m R) :
    flattenBlock A * blockDiagonal' D = flattenBlock (fun i j => A i j * D j) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.mul_apply,Fintype.sum_sigma,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [flattenBlock,Matrix.mul_apply]
  · intro l _ hl
    simp [blockDiagonal'_apply_ne D _ _ hl]
def unipotentDiagonalConj (d : Prescribed.BlockGL m R) (u : blockUnipotent m R) : blockUnipotent m R :=
  unipotentFromCoordinates m R (fun a => (d a.val.1).inv * unipotentToCoordinates m R u a * (d a.val.2).val)
theorem unipotentDiagonalConj_actual (d : Prescribed.BlockGL m R) (u : blockUnipotent m R) :
    (unipotentDiagonalConj m d u).val = (Prescribed.blockGL m d)⁻¹ * u.val * Prescribed.blockGL m d := by
  apply Units.ext
  change flattenBlock (unipotentBlock m R _) =
    blockDiagonal' (fun i => (d i).inv) * u.val.val * blockDiagonal' (fun i => (d i).val)
  rw [←show flattenBlock (unpackBlock u.val.val) = u.val.val from rfl,
    blockDiagonal_left_general,blockDiagonal_right_general]
  apply congrArg flattenBlock
  funext i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact unipotentBlock_upper m R _ _ _ hij
  · rw [unipotentBlock_diag,u.property.2,Matrix.mul_one,(d i).inv_val]
  · rw [unipotentBlock_lower m R _ _ _ hij,u.property.1 _ _ hij,Matrix.mul_zero,Matrix.zero_mul]
end
end Matrices
