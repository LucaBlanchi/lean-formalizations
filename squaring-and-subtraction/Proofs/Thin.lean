module

public import Proofs.Quiet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Digit obstruction for a short suffix following a long run. -/
@[expose] public section
namespace AMC

/-- A nonnegative polynomial in X of coefficient sum at most M. -/
inductive Thin (X : ℕ) : ℕ → ℕ → Prop
  | term (x i : ℕ) : Thin X (x*X^i) x
  | plus {x y m n : ℕ} : Thin X x m → Thin X y n → Thin X (x+y) (m+n)
  | weaken {x m n : ℕ} : Thin X x m → m ≤ n → Thin X x n

variable {X x y m n : ℕ}

theorem Thin.constant (h : x ≤ m) : Thin X x m := by
  simpa using (Thin.term (X:=X) x 0).weaken h

theorem Thin.variable (h : 1 ≤ m) : Thin X X m := by
  simpa using (Thin.term (X:=X) 1 1).weaken h

theorem Thin.mul_term (hx : Thin X x m) (y j : ℕ) :
    Thin X (x*(y*X^j)) (m*y) := by
  induction hx with
  | term x i =>
    rw [show x*X^i*(y*X^j) = x*y*X^(i+j) by rw [pow_add]; ring]
    exact .term _ _
  | plus _ _ h₁ h₂ =>
    rw [add_mul,add_mul]
    exact .plus h₁ h₂
  | weaken _ le ih => exact ih.weaken (Nat.mul_le_mul_right _ le)

theorem Thin.mul (hx : Thin X x m) (hy : Thin X y n) :
    Thin X (x*y) (m*n) := by
  induction hy with
  | term y j => exact hx.mul_term y j
  | plus _ _ h₁ h₂ =>
    rw [mul_add,mul_add]
    exact .plus h₁ h₂
  | weaken _ le ih => exact ih.weaken (Nat.mul_le_mul_left _ le)

theorem Thin.mod_le (hx : Thin X x m) (hX : 0 < X) (j : ℕ) :
    x % X^(j+1) ≤ m*X^j := by
  induction hx with
  | term x i =>
    rcases le_or_gt i j with hi|hi
    · exact (Nat.mod_le _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX hi))
    have hd : X^(j+1) ∣ x*X^i := dvd_mul_of_dvd_right (pow_dvd_pow X hi) _
    rw [Nat.mod_eq_zero_of_dvd hd]
    exact Nat.zero_le _
  | plus _ _ h₁ h₂ =>
    rw [Nat.add_mod,add_mul]
    exact (Nat.mod_le _ _).trans (Nat.add_le_add h₁ h₂)
  | weaken _ le ih => exact ih.trans (Nat.mul_le_mul_right _ le)

variable {a : ℕ → ℕ} {r c d : ℕ}

theorem Quiet.thin (h : Quiet a r d c) (hc : c ≤ r) :
    Thin (a c) (a r) ((high a d)^(2^(r-c))) := by
  have two := high_two a d
  have aux (i : ℕ) (hi : i ≤ r) (ok : i ≤ d ∨ c ≤ i) :
      Thin (a c) (a i) ((high a d)^(2^(i-c))) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rcases ok with hd|hci
      · exact Thin.constant ((le_high hd).trans (Nat.le_self_pow (by positivity) _))
      by_cases last : i = c
      · subst i
        exact Thin.variable (Nat.one_le_iff_ne_zero.mpr (by positivity))
      obtain _|i := i
      · omega
      obtain ⟨j,hj,k,hk,vj,vk,e⟩ := h.2 i (by omega) hi
      have parent (j : ℕ) (hj : j ≤ i) (vj : j ≤ d ∨ c ≤ j) :
          Thin (a c) (a j) ((high a d)^(2^(i-c))) :=
        (ih j (by omega) (by omega) vj).weaken (Nat.pow_le_pow_right (by omega)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      have u := parent j hj vj
      have v := parent k hk vk
      rw [show i.succ-c = i-c+1 by omega,pow_succ,pow_mul,sq]
      rcases e with e|e
      · rw [e]
        refine (u.plus v).weaken ?_
        rw [← two_mul]
        exact Nat.mul_le_mul_right _ (two.trans (Nat.le_self_pow (by positivity) _))
      · rw [e]
        exact u.mul v
  exact aux _ le_rfl (.inr hc)

end AMC
