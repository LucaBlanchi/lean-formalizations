module

public import Matrices.MatrixJacobian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic

@[expose] public section

namespace Matrices
open Matrix

/-- The determinant of the derivative of inversion is the expected inverse square power. -/
theorem inverse_tangent_abs_det (a : ℕ) (Z : Matrix (Fin a) (Fin a) ℝ) :
    |LinearMap.det (-matrix_transport Z Z)| = |Z.det|^(2*a) := by
  rw [show -matrix_transport Z Z = (-1 : ℝ) • matrix_transport Z Z by exact (neg_one_smul ℝ (matrix_transport Z Z)).symm,
    LinearMap.det_smul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    matrix_transport_abs_det]
  simp only [Fintype.card_fin]
  rw [← pow_add]
  congr 1
  omega

end Matrices
