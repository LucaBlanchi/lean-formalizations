module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Data.Int.Order.Units
public import Mathlib.Basic.Real.Basic

@[expose] public section


namespace Matrices
open Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ (ι → ℤ))

/-- The basis vectors are columns. -/
theorem integer_basis_det_unit :
    IsUnit (Matrix.of fun i j => b j i).det := by
  have he : (Pi.basisFun ℤ ι).toMatrix b = Matrix.of fun i j => b j i := by
    ext i j
    rw [Basis.toMatrix_apply, Pi.basisFun_repr, Matrix.of_apply]
  rw [← he, ← Basis.det_apply]
  exact (Pi.basisFun ℤ ι).isUnit_det b

theorem integer_basis_det :
    (Matrix.of fun i j => b j i).det = 1 ∨ (Matrix.of fun i j => b j i).det = -1 :=
  Int.isUnit_eq_one_or (integer_basis_det_unit b)

theorem integer_basis_abs_det : |(Matrix.of fun i j => b j i).det| = 1 :=
  Int.isUnit_iff_abs_eq.mp (integer_basis_det_unit b)

theorem integer_basis_abs_det_cast (K : Type*) [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] :
    |(Matrix.of fun i j => (b j i : K)).det| = 1 := by
  change |((Matrix.of fun i j => b j i).map (Int.cast : ℤ → K)).det| = 1
  rw [← Int.cast_det, ← Int.cast_abs, integer_basis_abs_det, Int.cast_one]

theorem integer_basis_abs_det_rat :
    |(Matrix.of fun i j => (b j i : ℚ)).det| = 1 :=
  integer_basis_abs_det_cast b ℚ

theorem integer_basis_abs_det_real :
    |(Matrix.of fun i j => (b j i : ℝ)).det| = 1 :=
  integer_basis_abs_det_cast b ℝ

end Matrices
