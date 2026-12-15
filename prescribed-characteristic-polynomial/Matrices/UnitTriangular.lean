module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section


namespace Matrices

/-- The diagonal-one condition makes the triangular matrix invertible, and the
inverse has the same lower zero pattern. -/
theorem unit_triangular_inverse {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ i, U i i = 1) (hlower : ∀ i j, j < i → U i j = 0) :
    ∃ V : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, j < i → V i j = 0) ∧ U * V = 1 ∧ V * U = 1 := by
  have hU : U.IsUpperTriangular := fun {i j} hij => hlower i j hij
  have hd : IsUnit U.det := by
    rw [Matrix.det_of_isUpperTriangular hU]
    simp [hdiag]
  let : Invertible U := (U.isUnit_iff_isUnit_det.mpr hd).invertible
  have hV : U⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hU
  exact ⟨U⁻¹, fun _ _ h => hV h, U.mul_nonsing_inv hd, U.nonsing_inv_mul hd⟩

end Matrices
