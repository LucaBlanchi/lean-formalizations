module

public import Mathlib.Tactic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

namespace AiMath.Quantum

open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The two compression defects of a real symmetric block involution are
the two Gram matrices of its off-diagonal block, as used in §2. -/
theorem block_involution_defects
    (J : Matrix ι ι ℝ) (H : Matrix κ κ ℝ) (X : Matrix ι κ ℝ)
    (hU : Matrix.fromBlocks J X X.transpose H *
      Matrix.fromBlocks J X X.transpose H = 1) :
    1 - J * J = X * X.transpose ∧
      1 - H * H = X.transpose * X := by
  have hJ : J * J + X * X.transpose = 1 := by
    ext i j
    have h := congrArg (fun M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ =>
      M (Sum.inl i) (Sum.inl j)) hU
    simpa [Matrix.fromBlocks_multiply, Matrix.one_apply] using h
  have hH : X.transpose * X + H * H = 1 := by
    ext i j
    have h := congrArg (fun M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ =>
      M (Sum.inr i) (Sum.inr j)) hU
    simpa [Matrix.fromBlocks_multiply, Matrix.one_apply] using h
  constructor
  · exact sub_eq_iff_eq_add.mpr (by rw [← hJ]; abel)
  · exact sub_eq_iff_eq_add.mpr (by rw [← hH])

/-- The traces of the two rectangular Gram products agree. -/
theorem rectangular_gram_trace (X : Matrix ι κ ℝ) :
    Matrix.trace (X * X.transpose) = Matrix.trace (X.transpose * X) := by
  exact Matrix.trace_mul_comm X X.transpose

/-- The trace defect is precisely the squared Frobenius mass of the
off-diagonal block. This is prior to applying the square-root function. -/
theorem block_involution_trace_defect
    (J : Matrix ι ι ℝ) (H : Matrix κ κ ℝ) (X : Matrix ι κ ℝ)
    (hU : Matrix.fromBlocks J X X.transpose H *
      Matrix.fromBlocks J X X.transpose H = 1) :
    Matrix.trace (1 - J * J) = ∑ i, ∑ j, (X i j)^2 := by
  rw [(block_involution_defects J H X hU).1]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pow_two]

/-- Entrywise squared mass bounds the diagonal defect. In this block
identity it is an equality, before the operator absolute-value step. -/
theorem block_involution_diagonal_defect
    (J : Matrix ι ι ℝ) (H : Matrix κ κ ℝ) (X : Matrix ι κ ℝ)
    (hU : Matrix.fromBlocks J X X.transpose H *
      Matrix.fromBlocks J X X.transpose H = 1) (i : ι) :
    (1 - J * J) i i = ∑ j, (X i j)^2 := by
  rw [(block_involution_defects J H X hU).1]
  simp [Matrix.mul_apply, pow_two]

#print axioms block_involution_defects
#print axioms block_involution_trace_defect

end AiMath.Quantum
