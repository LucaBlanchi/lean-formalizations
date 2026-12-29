module
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.ZMod.Basic
@[expose] public section
noncomputable section
namespace FiniteResidual

abbrev Bits := ℕ → Bool
def m (n : ℕ) : ℤ := (2^(n+2)).factorial
def u (r : Bits) : ℕ → ℤ
  | 0 => 0
  | n+1 => u r n + if r n then m n else 0

theorem big (n : ℕ) : 6 ≤ m n := by
  have hh : 3 ≤ 2^(n+2) := (show 3 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h : Nat.factorial 3 ≤ (2^(n+2)).factorial := Nat.factorial_le hh
  unfold m; change 6 ≤ (2^(n+2)).factorial at h; exact_mod_cast h

theorem pos (n : ℕ) : 0 < m n := by linarith [big n]

theorem square_div (n : ℕ) : m n*m n ∣ m (n+1) := by
  unfold m
  rw [show n+1+2 = n+2+1 by omega,pow_succ 2 (n+2),mul_two]
  exact_mod_cast Nat.factorial_mul_factorial_dvd_factorial_add (2^(n+2)) (2^(n+2))

theorem bigger (n : ℕ) : 2*m n < m (n+1) := by
  have hl := Int.le_of_dvd (pos _) (square_div n)
  nlinarith [big n]

theorem grows {a b : ℕ} (h : a < b) : m a < m b :=
  strictMono_nat_of_lt_succ (f:=m) (fun i => by linarith [pos i,bigger i]) h

theorem divides {a b : ℕ} (h : a ≤ b) : m a ∣ m b := by
  unfold m
  exact_mod_cast Nat.factorial_dvd_factorial (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.add_le_add_right h 2))

theorem modulus {q : ℕ} (p : 0 < q) : (q : ℤ) ∣ m q := by
  unfold m
  exact_mod_cast Nat.dvd_factorial p ((Nat.lt_two_pow_self (n:=q+2)).le.trans' (by omega))

theorem coherent (r : Bits) {a b : ℕ} (h : a ≤ b) : m a ∣ u r b - u r a := by
  induction h with
  | refl => simp
  | @step b h ih =>
    rw [u,add_sub_right_comm]
    exact dvd_add ih (by split; exact divides h; exact dvd_zero _)

theorem small_eq {a b : ℤ} (h : a ∣ b) (l : -a < b) (r : b < a) : b = 0 := by
  rcases lt_trichotomy b 0 with hb|hb|hb
  · have := Int.le_of_dvd (neg_pos.mpr hb) (dvd_neg.mpr h); omega
  · exact hb
  have := Int.le_of_dvd hb h; omega

theorem split {r s : Bits} (diff : r ≠ s) : ∃ n, ¬m n ∣ u r n - u s n := by
  by_contra! h
  apply diff
  funext n
  have e : ∀ i, u r i = u s i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      apply sub_eq_zero.mp
      apply small_eq (h _)
      all_goals
        rw [u,u,ih]
        have p := pos i
        split_ifs <;> linarith [bigger i]
  have he := e (n+1)
  rw [u,u,e n] at he
  cases a : r n <;> cases b : s n <;> simp [a,b,(pos n).ne'] at he ⊢

end FiniteResidual
