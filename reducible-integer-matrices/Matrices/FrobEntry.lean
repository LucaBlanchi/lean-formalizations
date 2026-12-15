module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section


/-! The Frobenius norm used in the adapted coordinate bounds of §2. -/
namespace Matrices

open Matrix Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

noncomputable def frob (A : Matrix ι κ ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (A i j)^2)

theorem frob_nonneg (A : Matrix ι κ ℝ) : 0 ≤ frob A :=
  Real.sqrt_nonneg _

theorem frob_sq (A : Matrix ι κ ℝ) : frob A ^ 2 = ∑ i, ∑ j, (A i j)^2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

theorem frob_entry (A : Matrix ι κ ℝ) (i : ι) (j : κ) : |A i j| ≤ frob A := by
  have h₁ : (A i j)^2 ≤ ∑ k, (A i k)^2 :=
    single_le_sum (f := fun k => (A i k)^2) (fun _ _ => sq_nonneg _) (mem_univ j)
  have h₂ : (∑ k, (A i k)^2) ≤ ∑ l, ∑ k, (A l k)^2 :=
    single_le_sum (f := fun l => ∑ k, (A l k)^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
  simpa only [Real.sqrt_sq_eq_abs, frob] using Real.sqrt_le_sqrt (h₁.trans h₂)

theorem frob_trace (A : Matrix ι κ ℝ) : frob A = Real.sqrt (A * Aᵀ).trace := by
  simp only [frob, Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]

theorem frob_orthogonal_left [DecidableEq ι] (A : Matrix ι κ ℝ)
    {U : Matrix ι ι ℝ} (h : Uᵀ * U = 1) : frob (U * A) = frob A := by
  rw [frob_trace, frob_trace, transpose_mul, ← Matrix.mul_assoc,
    trace_mul_cycle, ← Matrix.mul_assoc, h, Matrix.one_mul]

theorem frob_orthogonal_right [DecidableEq κ] (A : Matrix ι κ ℝ)
    {U : Matrix κ κ ℝ} (h : Uᵀ * U = 1) : frob (A * Uᵀ) = frob A := by
  rw [frob_trace, frob_trace, transpose_mul, transpose_transpose, ← Matrix.mul_assoc,
    Matrix.mul_assoc A, h, Matrix.mul_one]

theorem frob_orthogonal_conj [DecidableEq ι] (A : Matrix ι ι ℝ)
    {U : Matrix ι ι ℝ} (h : Uᵀ * U = 1) : frob (U * A * Uᵀ) = frob A := by
  rw [frob_orthogonal_right _ h, frob_orthogonal_left _ h]

end Matrices
