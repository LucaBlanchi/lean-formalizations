module

public import Matrices.InverseEigenvalueCount
public import Matrices.MatrixBox
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section


namespace Matrices
open Matrix Finset
noncomputable section

/-- Retain all off-diagonal entries and erase the diagonal. -/
def offDiagonal {R : Type*} [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :=
  Matrix.of fun i j => if i = j then 0 else A i j

theorem int_diagonal_fiber_card {n : ℕ} (C₀ : Matrix (Fin n) (Fin n) ℤ)
    (p : Polynomial ℚ) (s : Finset (Matrix (Fin n) (Fin n) ℤ))
    (hchar : ∀ A ∈ s, (A.map (Int.castRingHom ℚ)).charpoly = p)
    (hoff : ∀ A ∈ s, ∀ i j, i ≠ j → A i j = C₀ i j) : s.card ≤ n^n := by
  classical
  let f := fun A : Matrix (Fin n) (Fin n) ℤ => A.map (Int.castRingHom ℚ)
  have hi : Function.Injective f := by
    intro A B he
    ext i j
    exact Int.cast_injective (congrArg (fun M => M i j) he)
  rw [← card_image_of_injective s hi]
  apply matrix_diagonal_fiber_card n (f C₀) p
  · intro A hA
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    exact hchar B hB
  · intro A hA i j hij
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    change (B i j : ℚ) = (C₀ i j : ℚ)
    rw [hoff B hB i j hij]

/-- At fixed characteristic polynomial, only the off-diagonal entry boxes cost powers of T. -/
theorem fixed_charpoly_offDiagonal_card {n : ℕ} (p : Polynomial ℚ)
    (s : Finset (Matrix (Fin n) (Fin n) ℤ))
    (hchar : ∀ A ∈ s, (A.map (Int.castRingHom ℚ)).charpoly = p) :
    s.card ≤ n^n * (s.image offDiagonal).card := by
  classical
  calc
    s.card = ∑ B ∈ s.image offDiagonal, (s.filter fun A => offDiagonal A = B).card :=
      card_eq_sum_card_image offDiagonal s
    _ ≤ ∑ _B ∈ s.image offDiagonal, n^n := by
      apply sum_le_sum
      intro B _
      apply int_diagonal_fiber_card B p
      · intro A hA
        exact hchar A (mem_filter.mp hA).1
      · intro A hA i j hij
        have he := congrArg (fun M => M i j) (mem_filter.mp hA).2
        simpa [offDiagonal,hij] using he
    _ = _ := by simp [Nat.mul_comm]

theorem fixed_charpoly_box_card {n : ℕ} (p : Polynomial ℚ)
    (s : Finset (Matrix (Fin n) (Fin n) ℤ))
    (hchar : ∀ A ∈ s, (A.map (Int.castRingHom ℚ)).charpoly = p)
    (R : Fin n → Fin n → ℝ) (hR : ∀ i j, 0 ≤ R i j)
    (hbox : ∀ A ∈ s, ∀ i j, |(A i j : ℝ)| ≤ R i j) :
    (s.card : ℝ) ≤ (n^n : ℕ) * ∏ i, ∏ j, (if i=j then 1 else 1+2*R i j) := by
  classical
  have h := matrix_box_card (s.image offDiagonal) (fun i j => if i=j then 0 else R i j)
    (fun i j => by split_ifs; exacts [le_rfl,hR i j]) (by
      intro A hA i j
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
      by_cases he : i = j
      · simp [offDiagonal,he]
      · simpa [offDiagonal,he] using hbox B hB i j)
  have he : (∏ i, ∏ j, (1+2*(if i=j then 0 else R i j))) =
      ∏ i, ∏ j, (if i=j then 1 else 1+2*R i j) := by
    apply prod_congr rfl
    intro i _
    apply prod_congr rfl
    intro j _
    split_ifs <;> norm_num
  rw [he] at h
  have hc := Nat.cast_le (α := ℝ) |>.mpr (fixed_charpoly_offDiagonal_card p s hchar)
  rw [Nat.cast_mul] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

end
end Matrices
