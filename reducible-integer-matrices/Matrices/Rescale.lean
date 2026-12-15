module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section


namespace Matrices
open Matrix

theorem undo_scale {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (Y : Matrix (Fin n) (Fin n) ℝ) {L : ℝ}
    (h : ∀ i j, |(diagonal a * Y * diagonal (fun k => (a k)⁻¹)) i j| ≤ L)
    (i j : Fin n) : |Y i j| ≤ L * (a j / a i) := by
  specialize h i j
  rw [mul_diagonal, diagonal_mul, abs_mul, abs_mul, abs_of_pos (ha i), abs_inv,
    abs_of_pos (ha j)] at h
  have hi := ha i
  have hj := ha j
  calc
    _ = a i * |Y i j| * (a j)⁻¹ * (a j / a i) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h (div_pos hj hi).le

end Matrices
