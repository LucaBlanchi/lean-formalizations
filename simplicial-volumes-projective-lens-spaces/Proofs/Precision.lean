module

public import Proofs.WeightedCap

@[expose] public section
namespace CyclicBar

variable {m : ℕ} [NeZero m]

theorem exactCarry : exactTwo (carry (m:=m)) := by
  intro a b c
  have ha := add_digit a b
  have hb := add_digit b c
  have hc := add_digit (a+b) c
  have hd := add_digit a (b+c)
  rw [add_assoc] at hc
  have h : m * (digit a b + digit (a+b) c) = m * (digit a (b+c) + digit b c) := by
    rw [mul_add,mul_add]; omega
  have e := Nat.eq_of_mul_eq_mul_left (NeZero.pos m) h
  have g (i j : ZMod m) : (carry i j).val = digit i j := by
    unfold carry digit
    split <;> decide
  simp only [g]; exact e

theorem cost_bound (hm : 8 ∣ m) (k : ℕ) (z : Weighted (ZMod m))
    (u : Uniform4 z (2*(k+1)+1)) (h : Cycle4 z)
    (d : eval (reduction z) (oddTest (k+1)) = 1) :
    8*2^k ≤ cost z := by
  induction k generalizing z with
  | zero => exact cost_three hm u h d
  | succ k ih =>
    rw [show 2*(k+1+1)+1 = 2*(k+1)+1+2 by omega] at u
    have e : eval (cut carry (reduction z)) (oddTest (k+1)) = 1 := by rw [eval_cut]; exact d
    have i := ih (split4 carry z) (uniform_split4 _ u) (cycle_split4 h u exactCarry)
      (by rw [reduction_split4]; exact e)
    have j := ih (split4 (fun a b => carry a b + 1) z) (uniform_split4 _ u)
      (cycle_split4 h u exactCarry.other) (by
        rw [reduction_split4,pair_transfer (red_cycle h) (red_uniform u) carry
          (odd_closed (by omega) (k+1))]
        exact e)
    rw [←cost_split4 carry u,pow_succ,←mul_assoc]
    omega

end CyclicBar
