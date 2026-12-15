module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.Abel

@[expose] public section


open Finset
namespace Matrices

variable {K : Type*} [Ring K] {r : ℕ} {m : Fin r → ℕ}
    {U M N : ∀ i j, Matrix (Fin (m i)) (Fin (m j)) K}

private theorem block_diag_product
    (u : ∀ i j, j < i → U i j = 0)
    (v : ∀ i j, j < i → M i j = 0) (i : Fin r) :
    (∑ k, U i k * M k i) = U i i * M i i := by
  refine sum_eq_single_of_mem i (mem_univ i) ?_
  intro k _ hki
  rcases lt_or_gt_of_ne hki with hk | hk
  · rw [u i k hk, Matrix.zero_mul]
  · rw [v k i hk, Matrix.mul_zero]

private theorem block_upper_product
    (u : ∀ i j, j < i → U i j = 0)
    (v : ∀ i j, j < i → M i j = 0) {i j : Fin r} (hij : i < j) :
    (∑ k, U i k * M k j) = U i i * M i j + U i j * M j j +
      ∑ k ∈ Ioo i j, U i k * M k j := by
  let f := fun k => U i k * M k j
  have he : (∑ k, f k) = ∑ k ∈ Icc i j, f k := by
    refine (sum_subset (subset_univ _) ?_).symm
    intro k _ hk
    unfold f
    by_cases h : k < i
    · rw [u i k h, Matrix.zero_mul]
    · have h' : j < k := lt_of_not_ge fun h' => hk (mem_Icc.mpr ⟨le_of_not_gt h,h'⟩)
      rw [v k j h', Matrix.mul_zero]
  have hi : Icc i j = insert i (insert j (Ioo i j)) := by
    ext k
    simp only [mem_Icc, mem_insert, mem_Ioo]
    omega
  change (∑ k, f k) = f i + f j + ∑ k ∈ Ioo i j, f k
  rw [he, hi, sum_insert (by simp [hij.ne]), sum_insert (by simp), add_assoc]

/-- From UM = NU, with U upper unitriangular and M,N block upper triangular,
the diagonal blocks agree. -/
theorem block_recursion_diag
    (hU : ∀ i j, j < i → U i j = 0)
    (hM : ∀ i j, j < i → M i j = 0)
    (hN : ∀ i j, j < i → N i j = 0)
    (hdiag : ∀ i, U i i = 1)
    (hmul : ∀ i j, (∑ k, U i k * M k j) = ∑ k, N i k * U k j)
    (i : Fin r) : N i i = M i i := by
  have he := hmul i i
  rw [block_diag_product hU hM, block_diag_product hN hU, hdiag,
    Matrix.one_mul, Matrix.mul_one] at he
  exact he.symm

/-- Block-by-block recursion. The sum uses only smaller separations. -/
theorem block_recursion
    (hU : ∀ i j, j < i → U i j = 0)
    (hM : ∀ i j, j < i → M i j = 0)
    (hN : ∀ i j, j < i → N i j = 0)
    (hdiag : ∀ i, U i i = 1)
    (hmul : ∀ i j, (∑ k, U i k * M k j) = ∑ k, N i k * U k j)
    {i j : Fin r} (hij : i < j) :
    N i j = M i j + U i j * M j j - M i i * U i j +
      ∑ k ∈ Ioo i j, (U i k * M k j - N i k * U k j) := by
  have he := hmul i j
  rw [block_upper_product hU hM hij, block_upper_product hN hU hij, hdiag, hdiag,
    Matrix.one_mul, Matrix.mul_one, block_recursion_diag hU hM hN hdiag hmul] at he
  rw [sum_sub_distrib]
  calc
    _ = M i i * U i j + N i j + (∑ k ∈ Ioo i j, N i k * U k j) -
        M i i * U i j - (∑ k ∈ Ioo i j, N i k * U k j) := by abel
    _ = _ := by rw [← he]; abel

end Matrices
