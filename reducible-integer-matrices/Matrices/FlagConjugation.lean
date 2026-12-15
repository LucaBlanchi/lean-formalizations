module

public import Mathlib.Data.Matrix.Block

@[expose] public section


open Matrix
namespace Matrices

variable {K ι κ : Type*} [Ring K] [Fintype ι] [Fintype κ]

/-- The diagonal basis changes and the shear separate in the upper block. -/
theorem flag_conjugation (R R' B : Matrix ι ι K) (S S' C : Matrix κ κ K)
    (X Z : Matrix ι κ K) :
    fromBlocks R (R * X) 0 S * fromBlocks B Z 0 C * fromBlocks R' (-(X * S')) 0 S' =
    fromBlocks (R * B * R') (R * (Z + X * C - B * X) * S') 0 (S * C * S') := by
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
    Matrix.mul_neg, Matrix.neg_mul, neg_zero, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc, sub_eq_neg_add]

variable [DecidableEq ι] [DecidableEq κ]

theorem flag_right_inverse {R R' : Matrix ι ι K} {S S' : Matrix κ κ K}
    (hR : R * R' = 1) (hS : S * S' = 1) (X : Matrix ι κ K) :
    fromBlocks R (R * X) 0 S * fromBlocks R' (-(X * S')) 0 S' = 1 := by
  simp [fromBlocks_multiply, Matrix.mul_assoc, hR, hS]

theorem flag_left_inverse {R R' : Matrix ι ι K} {S S' : Matrix κ κ K}
    (hR : R' * R = 1) (hS : S' * S = 1) (X : Matrix ι κ K) :
    fromBlocks R' (-(X * S')) 0 S' * fromBlocks R (R * X) 0 S = 1 := by
  simp [fromBlocks_multiply, Matrix.mul_assoc, ← Matrix.mul_assoc R' R X, hR, hS]

end Matrices
