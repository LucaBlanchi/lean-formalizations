module

public import Proofs.Fast
public import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The seven-bit example, using the reciprocal polynomial. -/
@[expose] public section
namespace AMC
open Filter Set Topology

theorem digits_join {x y k : ℕ} (hy : 0 < y) (hk : (Nat.digits 2 x).length ≤ k) :
    (Nat.digits 2 (x + 2^k*y)).sum = (Nat.digits 2 x).sum + (Nat.digits 2 y).sum := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [← Nat.digits_append_zeroes_append_digits (by decide) hy,List.sum_append,
    List.sum_append,List.sum_replicate,smul_zero,add_zero]

theorem seven_bits {t : ℕ} (ht : 3 ≤ t) :
    (Nat.digits 2 (quartic 2 (tower t)^2)).sum = 7 := by
  have he : 8 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ht
  have h16 : (Nat.digits 2 16).length ≤ 8 := by decide
  have h32 : (Nat.digits 2 32).length ≤ 8 := by decide
  have h28 : (Nat.digits 2 28).length ≤ 8 := by decide
  have h4 : (Nat.digits 2 4).length ≤ 8 := by decide
  have ht' := tower_big t
  rw [seven_square ht',show 16 + 32*tower t + 28*tower t^4 + 4*tower t^7 + tower t^8 =
    16 + tower t * (32 + (tower t)^3 * (28 + (tower t)^3 * (4 + tower t*1))) by ring]
  unfold tower
  rw [← pow_mul,digits_join (by positivity) (h16.trans he),
    digits_join (by positivity) (h32.trans (by omega)),
    digits_join (by positivity) (h28.trans (by omega)),
    digits_join (by decide) (h4.trans he)]
  decide

theorem seven_result (g : ℕ) :
    ∀ᶠ t : ℕ in atTop, (Nat.digits 2 (quartic 2 (tower t)^2)).sum = 7 ∧
      length (quartic 2 (tower t)^2) + g < length (quartic 2 (tower t)) := by
  filter_upwards [eventually_ge_atTop 3,seven_gap g] with t ht he
  exact ⟨seven_bits ht,he⟩

end AMC
