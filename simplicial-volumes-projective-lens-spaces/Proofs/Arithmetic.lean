module

public import Proofs.Defs

@[expose] public section
namespace CyclicBar

theorem choice_bit (x : F) : x = 0 ∨ x = 1 := by revert x; decide

variable {m : ℕ} [NeZero m]

def digit (a b : ZMod m) : ℕ := if m ≤ a.val + b.val then 1 else 0

theorem add_digit (a b : ZMod m) :
    (a+b).val + m * digit a b = a.val + b.val := by
  unfold digit; split
  · rename_i h; rw [ZMod.val_add_of_le h,mul_one]; omega
  · rename_i h; rw [ZMod.val_add_of_lt (by omega),mul_zero,add_zero]

omit [NeZero m] in
theorem cast_digit (a b : ZMod m) : (digit a b : F) = carry a b := by
  unfold digit carry; split <;> simp

theorem carry_cocycle (a b c : ZMod m) :
    carry a b + carry (a+b) c = carry a (b+c) + carry b c := by
  have ha := add_digit a b
  have hb := add_digit b c
  have hc := add_digit (a+b) c
  have hd := add_digit a (b+c)
  rw [add_assoc] at hc
  have h : m * (digit a b + digit (a+b) c) = m * (digit a (b+c) + digit b c) := by
    rw [mul_add,mul_add]; omega
  have e := Nat.eq_of_mul_eq_mul_left (NeZero.pos m) h
  simp only [← cast_digit,← Nat.cast_add,e]

theorem bit_add (hm : 2 ∣ m) (a b : ZMod m) : bit (a+b) = bit a + bit b := by
  have h := congrArg (Nat.cast : ℕ → F) (add_digit a b)
  push_cast at h
  simpa [(ZMod.natCast_eq_zero_iff m 2).mpr hm,bit] using h

def second (a : ZMod m) : F := ↑(a.val/2)

theorem second_add (hm : 4 ∣ m) (a b : ZMod m) :
    second (a+b) + second a + second b = bit a * bit b := by
  have h : (a+b).val / 2 + m/2 * digit a b =
      a.val/2 + b.val/2 + ((a.val%2)*(b.val%2)) := by
    have d := add_digit a b
    simp only [digit] at d ⊢
    rcases (show a.val%2=0 ∨ a.val%2=1 by omega) with ha|ha <;>
      rw [ha] <;> by_cases ε : m ≤ a.val+b.val <;> simp [ε] at d ⊢ <;> omega
  have h' := congrArg (Nat.cast : ℕ → F) h
  have mod2 (n : ℕ) : (↑(n%2) : F) = n := by
    rw [ZMod.natCast_eq_natCast_iff]; exact Nat.mod_mod _ _
  push_cast at h'
  rw [mod2,mod2,(ZMod.natCast_eq_zero_iff (m/2) 2).mpr (by omega)] at h'
  unfold bit second
  grind

end CyclicBar
