module

public import Proofs.Gains.Weights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A long right operand contributes very little. Dropping its contribution
in the leading bound costs less than one unit in the final trace. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset

variable {B i j e f k m s n T : ℕ} {a : Trace B} {z y : Mask}

def long (a : Trace B) (T i : ℕ) := (range i).filter fun e => T < a.q e

@[simp] lemma mem_long : e ∈ long a T i ↔ e < i ∧ T < a.q e := by simp [long]

lemma num_long (a : Trace B) (T i : ℕ) : (long a T i).card ≤ i :=
  (card_filter_le _ _).trans_eq (card_range _)

lemma long_bound (a : Trace B) (T : ℕ) (l : i ≤ B) :
    (2:ℝ)^T * a.x i ≤ 2^T * 2^(i-(long a T i).card) + i * 2^(B+i) := by
  induction i with
  | zero => simp [a.start]
  | succ i ih =>
    have li := Nat.le_of_succ_le l
    have g := a.gate _ l
    have old := ih (by omega)
    have num := num_long a T i
    have r : i ∉ long a T i := by simp
    rw [show B+i.succ=B+i+1 by omega,pow_succ,Nat.cast_succ]
    by_cases q : T < a.q i
    · have eq : long a T (i+1) = insert i (long a T i) := by
        simp [long,range_add_one,filter_insert,q]
      rw [eq,card_insert_of_notMem r,Nat.succ_sub_succ_eq_sub,g.sum,mul_add]
      have h := mul_le_mul_of_nonneg_left (a.le g.left li) (by positivity : 0 ≤ (2:ℝ)^T)
      have t : (2:ℝ)^T * (a.x (a.v i) / 2^a.q i) ≤ 2^(B+i) := by
        calc
          _ ≤ 2^a.q i * (a.x (a.v i) / 2^a.q i) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) q.le)
              (div_nonneg (a.pos (g.right.trans li)).le (by positivity))
          _ = a.x (a.v i) := mul_div_cancel₀ _ (by positivity)
          _ ≤ 2^(B+i) := (a.bound (g.right.trans li)).trans
            (pow_le_pow_right₀ (by norm_num) (by have := g.right;omega))
      linarith only [h,old,t,show (0:ℝ) ≤ (i+1:ℝ)*2^(B+i) by positivity]
    have eq : long a T (i+1) = long a T i := by simp [long,range_add_one,filter_insert,q]
    rw [eq,Nat.succ_sub num,pow_succ]
    have h := mul_le_mul_of_nonneg_left (a.double l) (by positivity : 0 ≤ (2:ℝ)^T)
    linarith only [h,old,show (0:ℝ) ≤ 2^(B+i) by positivity]

def threshold (s : ℕ) := 20*(s+1)

lemma long_count (h : Ends a m j n) (hn : 2^m ≤ n) (b : B ≤ 6*s) :
    (long a (threshold s) B).card ≤ j := by
  have t := a.budget h hn le_rfl
  have l := long_bound a (threshold s) le_rfl
  let c := (long a (threshold s) B).card
  have u : c ≤ B := num_long _ _ _
  have small : (B:ℝ)*2^(B+B) < (2:ℝ)^threshold s := by
    calc
      _ ≤ (2:ℝ)^B*2^(B+B) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Nat.lt_two_pow_self (n:=B)).le) (by positivity)
      _ < (2:ℝ)^threshold s := by
        rw [←pow_add]
        exact pow_lt_pow_right₀ (by norm_num) (by unfold threshold;omega)
  by_contra! p
  have cj : j < c := p
  have z : (2:ℝ)^(B-c)+1 ≤ a.x B := by
    calc
      _ ≤ (2:ℝ)^(B-c)+2^(B-c) := add_le_add le_rfl (one_le_pow₀ (by norm_num))
      _ = 2^(B-c+1) := by rw [pow_succ,mul_two]
      _ ≤ 2^(B-j) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ a.x B := by
        apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^j)
        rw [←pow_add,Nat.sub_add_cancel (by omega)];exact t
  unfold c at z
  linarith only [l,small,mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ (2:ℝ)^threshold s)]

end ChainLengths.Gains
