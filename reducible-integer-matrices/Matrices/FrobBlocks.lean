module

public import Matrices.FrobEntry
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section


/-! Block bounds for the Frobenius norm. -/
namespace Matrices

open Matrix

variable {ι κ μ ν : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
    (A : Matrix ι μ ℝ) (B : Matrix ι ν ℝ) (C : Matrix κ μ ℝ) (D : Matrix κ ν ℝ)

theorem frob_fromBlocks_sq :
    frob (fromBlocks A B C D) ^ 2 = frob A ^ 2 + frob B ^ 2 + frob C ^ 2 + frob D ^ 2 := by
  simp only [frob_sq, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Finset.sum_add_distrib, add_assoc, add_left_comm]

theorem frob_le_fromBlocks₁₁ : frob A ≤ frob (fromBlocks A B C D) := by
  rw [← sq_le_sq₀ (frob_nonneg _) (frob_nonneg _), frob_fromBlocks_sq]
  exact ((le_add_of_nonneg_right (sq_nonneg _)).trans
    (le_add_of_nonneg_right (sq_nonneg _))).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem frob_le_fromBlocks₁₂ : frob B ≤ frob (fromBlocks A B C D) := by
  rw [← sq_le_sq₀ (frob_nonneg _) (frob_nonneg _), frob_fromBlocks_sq]
  exact ((le_add_of_nonneg_left (sq_nonneg _)).trans
    (le_add_of_nonneg_right (sq_nonneg _))).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem frob_le_fromBlocks₂₁ : frob C ≤ frob (fromBlocks A B C D) := by
  rw [← sq_le_sq₀ (frob_nonneg _) (frob_nonneg _), frob_fromBlocks_sq]
  exact (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans
    (le_add_of_nonneg_right (sq_nonneg _))

theorem frob_le_fromBlocks₂₂ : frob D ≤ frob (fromBlocks A B C D) := by
  rw [← sq_le_sq₀ (frob_nonneg _) (frob_nonneg _), frob_fromBlocks_sq]
  exact le_add_of_nonneg_left (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))

end Matrices
