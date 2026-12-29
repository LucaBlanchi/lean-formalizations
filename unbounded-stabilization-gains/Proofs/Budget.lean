module

public import Proofs.Trace
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A charge of 8k bits for small steps and k bits for medium ones. -/
@[expose] public section
namespace ChainLengths
open Finset
open scoped Classical

variable {B i j k N s : ℕ}

noncomputable def slowRate (k : ℕ) : ℝ := 1 + 1/(8*k : ℝ)

theorem slow_gt (hk : 0 < k) : 1 < slowRate k := by unfold slowRate; apply lt_add_of_pos_right; positivity

theorem slow_pow (hk : 0 < k) : slowRate k ^ (8*k) ≤ 2^2 := by
  unfold slowRate
  calc
    _ ≤ Real.exp (1/(8*k))^(8*k) := pow_le_pow_left₀ (by positivity)
      (by rw [add_comm]; exact Real.add_one_le_exp _) _
    _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; push_cast; field_simp
    _ ≤ _ := by linarith [Real.exp_one_lt_three]

theorem medium_pow (k : ℕ) : (7/4:ℝ)^(8*k) * 2^k ≤ 2^(8*k) := by
  rw [pow_mul,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

namespace Trace
variable (tr : Trace B)

def Slow (k i : ℕ) : Prop := tr.x (i+1) ≤ slowRate k * tr.x i
def Large (i : ℕ) : Prop := 7/4*tr.x i ≤ tr.x (i+1)
def Mid (k i : ℕ) : Prop := ¬tr.Slow k i ∧ ¬tr.Large i

noncomputable def slow (k : ℕ) : Finset ℕ := (range B).filter (tr.Slow k)
noncomputable def mid (k : ℕ) : Finset ℕ := (range B).filter (tr.Mid k)
noncomputable def large : Finset ℕ := (range B).filter tr.Large

noncomputable def cost (k i : ℕ) : ℕ :=
  (if tr.Slow k i then 8*k else 0) + (if tr.Mid k i then k else 0)

theorem step_budget (hi : i < B) (hk : 0 < k) :
    tr.x (i+1)^(8*k) * 2^tr.cost k i ≤ tr.x i^(8*k) * 2^(8*k+2) := by
  have hp := tr.pos hi.le
  have hp' := tr.pos hi
  unfold cost
  by_cases hs : tr.Slow k i
  · have hm : ¬ tr.Mid k i := fun h => h.1 hs
    rw [ite_eq_left hs,ite_eq_right hm,add_zero,pow_add (2:ℝ) _ 2]
    calc
      _ ≤ (slowRate k * tr.x i)^(8*k) * 2^(8*k) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp'.le hs _) (by positivity)
      _ ≤ _ := by
        rw [mul_pow]
        linarith only [mul_le_mul_of_nonneg_right (slow_pow hk)
          (by positivity : 0 ≤ tr.x i^(8*k)*2^(8*k))]
  rw [ite_eq_right hs,zero_add]
  by_cases hm : tr.Mid k i
  · rw [ite_eq_left hm]
    calc
      _ ≤ (7/4*tr.x i)^(8*k) * 2^k := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hp'.le (le_of_not_ge hm.2) _) (by positivity)
      _ ≤ tr.x i^(8*k) * 2^(8*k) := by
        rw [mul_pow]
        linarith only [mul_le_mul_of_nonneg_left (medium_pow k) (by positivity : 0 ≤ tr.x i^(8*k))]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  rw [ite_eq_right hm,pow_zero,mul_one]
  refine (pow_le_pow_left₀ hp'.le (tr.double hi) _).trans ?_
  rw [mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

theorem budget_sum (hk : 0 < k) (hi : i ≤ B) :
    tr.x i^(8*k) * 2^(∑ l ∈ range i, tr.cost k l) ≤ 2^((8*k+2)*i) := by
  induction i with
  | zero => simp [tr.start]
  | succ i ih =>
    rw [sum_range_succ,pow_add,mul_add,mul_one,pow_add]
    have h := mul_le_mul_of_nonneg_left (tr.step_budget hi hk)
      (by positivity : 0 ≤ (2:ℝ)^(∑ l ∈ range i, tr.cost k l))
    have h' := mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity : 0 ≤ (2:ℝ)^(8*k+2))
    linarith only [h,h']

theorem cost_bound (hk : 0 < k) (hl : (2:ℝ)^B ≤ tr.x B * 2^s) :
    8*k*(tr.slow k).card + k*(tr.mid k).card ≤ 8*k*s+2*B := by
  have hh := tr.budget_sum hk le_rfl
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl (8*k))
    (by positivity : 0 ≤ (2:ℝ)^(∑ l ∈ range B, tr.cost k l))
  let C := ∑ l ∈ range B, tr.cost k l
  have le : (2:ℝ)^(B*(8*k)+C) ≤ 2^((8*k+2)*B+s*(8*k)) := by
    rw [pow_add,pow_add _ ((8*k+2)*B),pow_mul,pow_mul _ s]
    rw [mul_pow] at h
    unfold C
    linarith only [h,mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ ((2:ℝ)^s)^(8*k))]
  have eq : C = 8*k*(tr.slow k).card + k*(tr.mid k).card := by
    simp only [C,cost,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,slow,mid]
    ring
  have := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp le
  rw [eq] at this
  nlinarith only [this]

end Trace
end ChainLengths
