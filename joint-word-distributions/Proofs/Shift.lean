module
public import Proofs.Triangular

@[expose] public section
noncomputable section
namespace WordTests
open Finset
variable {X Y : Type} [Fintype X] [Fintype Y]

def series (c : X → ℝ) (n : X → ℕ) (s : ℕ) := ∑ x, c x * (n x : ℝ)^s

theorem shift (c : X → ℝ) (n : X → ℕ) (d s : ℕ) :
    series (fun x => c x * ((n x : ℝ) - d)) n s =
      series c n (s+1) - (d : ℝ) * series c n s := by
  unfold series
  rw [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by rw [pow_succ]; ring

/-- Subtract d times each equation from its successor to kill the base d. -/
theorem leading (D : Finset ℕ) (n : X → ℕ) (m : Y → ℕ) (a : X) (b : Y)
    (same : n a = m b) (miss : n a ∉ D)
    (c : X → ℝ) (e : Y → ℝ)
    (cx : ∀ x, x ≠ a → c x ≠ 0 → n x ∈ D)
    (ey : ∀ y, y ≠ b → e y ≠ 0 → m y ∈ D)
    (eq : ∀ s ≤ D.card, series c n s = series e m s) : c a = e b := by
  induction D using Finset.induction_on generalizing c e with
  | empty =>
    have h := eq 0 (by simp)
    simp only [series,pow_zero,mul_one] at h
    rw [sum_eq_single a (fun x _ hx => by
      by_contra hn; exact notMem_empty _ (cx _ hx hn)) (by simp),
      sum_eq_single b (fun y _ hy => by
      by_contra hn; exact notMem_empty _ (ey _ hy hn)) (by simp)] at h
    exact h
  | @insert d D hd ih =>
    simp only [mem_insert,not_or] at miss
    have eq' (s : ℕ) (hs : s ≤ D.card) :
        series (fun x => c x * ((n x : ℝ) - d)) n s =
        series (fun y => e y * ((m y : ℝ) - d)) m s := by
      rw [shift,shift,eq _ (by rw [card_insert_of_notMem hd]; omega),
        eq _ (by rw [card_insert_of_notMem hd]; omega)]
    have h := ih miss.2 _ _ (by
      intro x hx hn
      rcases mem_insert.mp (cx x hx (left_ne_zero_of_mul hn)) with h|h
      · simp [h] at hn
      exact h) (by
      intro y hy hn
      rcases mem_insert.mp (ey y hy (left_ne_zero_of_mul hn)) with h|h
      · simp [h] at hn
      exact h) eq'
    rw [← same] at h
    exact mul_right_cancel₀ (sub_ne_zero.mpr (by exact_mod_cast miss.1)) h

end WordTests
