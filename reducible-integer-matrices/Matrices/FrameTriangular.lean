module

public import Matrices.Frame
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section


namespace Matrices.ReducedFrame
open Matrix
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {v w : Fin n → E} {u : Fin n → Fin n → ℝ}

theorem matrix_upper (h : ReducedFrame v w u) :
    (diagonal (fun i => ‖w i‖) * Matrix.of u).IsUpperTriangular := by
  intro i j hij
  rw [diagonal_mul, Matrix.of_apply, h.lower i j hij, mul_zero]

theorem matrix_diag_pos (h : ReducedFrame v w u) (i : Fin n) :
    0 < (diagonal (fun i => ‖w i‖) * Matrix.of u) i i := by
  rw [diagonal_mul, Matrix.of_apply, h.diag, mul_one]
  exact norm_pos_iff.mpr (h.nz i)
end Matrices.ReducedFrame
