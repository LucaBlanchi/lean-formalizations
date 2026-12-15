module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Tactic.Abel

@[expose] public section


namespace Matrices
open Matrix Polynomial
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

theorem polynomial_difference (A : Matrix ι ι K) (p : K[X]) :
    ∃ D : Matrix ι ι K[X], scalar ι p - C.mapMatrix (aeval A p) = D * A.charmatrix := by
  induction p using Polynomial.induction_on with
  | C a =>
    refine ⟨0, ?_⟩
    rw [zero_mul, sub_eq_zero, aeval_C, Algebra.algebraMap_eq_smul_one,
        smul_one_eq_diagonal, scalar_apply, RingHom.mapMatrix_apply, diagonal_map (map_zero _)]
  | add p q hp hq =>
    obtain ⟨D,hD⟩ := hp
    obtain ⟨E,hE⟩ := hq
    refine ⟨D+E, ?_⟩
    rw [map_add, map_add, map_add, add_mul, ← hD, ← hE]
    abel
  | monomial n a ih =>
    obtain ⟨D,hD⟩ := ih
    let B := C.mapMatrix (aeval A (C a * X ^ n))
    refine ⟨(X : K[X]) • D + B, ?_⟩
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval A), aeval_X,
      map_mul C.mapMatrix, add_mul, Matrix.smul_mul, ← hD]
    change scalar ι (C a * X ^ n) * scalar ι (X : K[X]) - B * C.mapMatrix A =
      (X : K[X]) • (scalar ι (C a * X ^ n) - B) + B * (scalar ι (X : K[X]) - C.mapMatrix A)
    rw [Matrix.mul_sub, scalar_apply X, ← smul_one_eq_diagonal, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_one, Matrix.mul_one, smul_sub]
    abel

theorem cofactor_dvd (A : Matrix ι ι K) {p q : K[X]}
    (hp : p ≠ 0) (ha : aeval A p = 0) (hc : A.charpoly = p*q) (i j : ι) :
    q ∣ A.charmatrix.adjugate i j := by
  obtain ⟨D,hD⟩ := polynomial_difference A p
  rw [ha, map_zero, sub_zero, scalar_apply, ← smul_one_eq_diagonal] at hD
  have he := congrArg (fun M => M * A.charmatrix.adjugate) hD
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, mul_adjugate,
      Matrix.mul_smul, Matrix.mul_one, ← Matrix.charpoly, hc] at he
  have e := congrArg (fun M => M i j) he
  change p * A.charmatrix.adjugate i j = p * q * D i j at e
  rw [mul_assoc] at e
  exact ⟨D i j, mul_left_cancel₀ hp e⟩
end Matrices
