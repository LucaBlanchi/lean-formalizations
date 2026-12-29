module

public import Proofs.Euclidean

@[expose] public section
open Equiv Finset
namespace ProductVolume
noncomputable section

/-- An odd number of signs sums to a nonzero integer. -/
theorem sum_signs {V : Type*} (P : Finset V) (x : V → ℝ)
    (h : ∀ i, x i = 1 ∨ x i = -1) :
    (P.card % 2 : ℕ) ≤ (∑ i ∈ P, x i) * (∑ i ∈ P, x i) := by
  let A := P.filter fun i => x i = 1
  let B := P.filter fun i => ¬x i = 1
  have hc : A.card + B.card = P.card := card_filter_add_card_filter_not _
  have s : ∑ i ∈ P, x i = (A.card : ℝ) - B.card := by
    rw [← sum_filter_add_sum_filter_not P (fun i => x i = 1)]
    rw [sum_congr rfl (fun i (hi : i ∈ A) => (show x i = 1 from (mem_filter.mp hi).2)),
      sum_congr rfl (fun i (hi : i ∈ B) => (h i).resolve_left (mem_filter.mp hi).2)]
    simp [A,B,sub_eq_add_neg]
  rw [s]
  by_cases e : P.card % 2 = 0
  · rw [e, Nat.cast_zero]; exact mul_self_nonneg _
  rw [show P.card % 2 = 1 by omega, Nat.cast_one]
  rcases (show A.card + 1 ≤ B.card ∨ B.card + 1 ≤ A.card by omega) with a|b
  · have : (A.card : ℝ) + 1 ≤ B.card := by exact_mod_cast a
    nlinarith
  · have : (B.card : ℝ) + 1 ≤ A.card := by exact_mod_cast b
    nlinarith

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {P : Finset V} {e : Perm V → ℝ} {a r : V}

theorem signs_pair (h : ∀ σ, e σ = 1 ∨ e σ = -1) :
    pair e e = Fintype.card (Perm V) := by
  unfold pair
  rw [sum_congr rfl (fun σ _ => (show e σ * e σ = 1 by rcases h σ with h|h <;> simp [h]))]
  simp

theorem Reads.row_moment (he : Reads P a e) (ha : a ∈ P) (hr : r ∈ P) (hne : a ≠ r)
    (hs : ∀ σ, e σ = 1 ∨ e σ = -1) :
    pair (pivot P a e) (pivot P a e) =
      P.card * ((Fintype.card (Perm V) : ℝ) + (P.card - 1 : ℝ) * pair e (shift r a e)) := by
  rw [pivot_moment he ha, ← add_sum_erase P _ ha]
  have sa : shift a a e = e := by
    ext σ; unfold shift; rw [show swap a a = (1 : Perm V) by simp; rfl, mul_one]
  have s (i) (hi : i ∈ P.erase a) :
      pair e (shift a i e) = pair e (shift r a e) := by
    rw [he.uniform (mem_erase.mp hi).2 hr (mem_erase.mp hi).1 hne.symm]
    unfold shift; rw [swap_comm r a]
  rw [sa, signs_pair hs, sum_congr rfl s, sum_const, nsmul_eq_mul, card_erase_of_mem ha,
    Nat.cast_sub (card_pos.mpr ⟨_,ha⟩), Nat.cast_one]

/-- Counting cyclic triangles via the second moment of signed row sums. -/
theorem Reads.row (he : Reads P a e) (ha : a ∈ P) (hr : r ∈ P) (hne : a ≠ r)
    (hs : ∀ σ, e σ = 1 ∨ e σ = -1) :
    (P.card % 2 : ℕ) * (Fintype.card (Perm V) : ℝ) ≤
      P.card * ((Fintype.card (Perm V) : ℝ) + (P.card - 1 : ℝ) * pair e (shift r a e)) := by
  have h := Finset.sum_le_sum (s := (univ : Finset (Perm V))) fun σ _ =>
    sum_signs P (fun i => e (σ * swap a i)) (fun _ => hs _)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm] at h
  change _ ≤ pair (pivot P a e) (pivot P a e) at h
  rw [he.row_moment ha hr hne hs] at h
  exact h

end
end ProductVolume
