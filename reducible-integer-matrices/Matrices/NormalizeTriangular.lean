module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Basic.Real.Basic

@[expose] public section


namespace Matrices
open Matrix

noncomputable def normalizeUpper {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :=
  diagonal (fun i => (A i i)⁻¹) * A

theorem normalizeUpper_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    normalizeUpper A i j = A i j / A i i := by
  simp [normalizeUpper, diagonal_mul, div_eq_mul_inv, mul_comm]

theorem normalizeUpper_diag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ha : ∀ i, A i i ≠ 0) (i : Fin n) : normalizeUpper A i i = 1 := by
  rw [normalizeUpper_apply, div_self (ha i)]

theorem normalizeUpper_upper {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ha : A.IsUpperTriangular) : (normalizeUpper A).IsUpperTriangular := by
  intro i j hij
  rw [normalizeUpper_apply, ha hij, zero_div]

theorem diagonal_normalizeUpper {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ha : ∀ i, A i i ≠ 0) : diagonal (fun i => A i i) * normalizeUpper A = A := by
  ext i j
  rw [diagonal_mul, normalizeUpper_apply, div_eq_mul_inv, mul_left_comm,
    mul_inv_cancel₀ (ha i), mul_one]
end Matrices
