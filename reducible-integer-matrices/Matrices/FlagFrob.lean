module

public import Matrices.BlockTriangular
public import Matrices.FrobEntry
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Linarith

@[expose] public section


namespace Matrices
open Finset
variable {r : ℕ} {m : Fin r → ℕ}

theorem frob_flatten_sq (U : BlockMat m ℝ) :
    frob (flattenBlock U)^2 = ∑ i, ∑ j, frob (U i j)^2 := by
  simp only [frob_sq, Fintype.sum_sigma, flattenBlock, Matrix.of_apply]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

theorem frob_block_le (U : BlockMat m ℝ) (i j : Fin r) :
    frob (U i j) ≤ frob (flattenBlock U) := by
  have h₁ : frob (U i j)^2 ≤ ∑ k, frob (U i k)^2 :=
    single_le_sum (f := fun k => frob (U i k)^2) (fun k _ => sq_nonneg _) (mem_univ j)
  have h₂ : (∑ k, frob (U i k)^2) ≤ ∑ l, ∑ k, frob (U l k)^2 :=
    single_le_sum (f := fun l => ∑ k, frob (U l k)^2) (fun l _ => sum_nonneg fun k _ => sq_nonneg _) (mem_univ i)
  have := h₁.trans h₂
  rw [← frob_flatten_sq] at this
  nlinarith [frob_nonneg (U i j), frob_nonneg (flattenBlock U)]
end Matrices
