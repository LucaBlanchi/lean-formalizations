module

public import Proofs.OptimalClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A finite binomial factorization for the majority catalyst. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Majority
open Finset Layers
open scoped Classical
variable {X : Type} {m l r h : ℕ}

def beta (m r : ℕ) := ((m+1:ℝ)*(m.choose r:ℝ))⁻¹

theorem beta_nonneg (m r) : 0 ≤ beta m r := by unfold beta;positivity
theorem beta_pos (h : r ≤ m) : 0 < beta m r := by
  have hh := Nat.choose_pos h
  unfold beta;positivity

theorem recurrence (hl : r ≤ l) (hm : l ≤ m) :
    (((l+1).choose (r+1):ℕ):ℝ) * beta (m+1) (r+1) =
      (l+1:ℝ)/(m+2) * ((l.choose r:ℝ)*beta m r) := by
  have he (n : ℕ) : (((n+1).choose (r+1):ℕ):ℝ) = (n+1:ℝ)*(n.choose r)/(r+1) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast (Nat.add_one_mul_choose_eq n r).symm
  have hp := Nat.choose_pos (hl.trans hm)
  rw [beta,beta,he,he]
  push_cast
  field_simp;ring

theorem beta_sum (hm : l ≤ m) :
    ∑ r ∈ range (l+1),(l.choose r:ℝ)*beta m r = (m+1-l:ℝ)⁻¹ := by
  induction l generalizing m with
  | zero => simp [beta]
  | succ l ih =>
    cases m with
    | zero => omega
    | succ m =>
      have h : l ≤ m := by omega
      rw [sum_range_succ']
      rw [sum_congr rfl (fun r hr => recurrence (Nat.le_of_lt_succ (mem_range.mp hr)) h),← mul_sum,ih h]
      have hp : (0:ℝ) < m+1-l := by linarith [show (l:ℝ) ≤ m by exact_mod_cast h]
      simp only [beta,Nat.choose_zero_right,Nat.cast_one,mul_one,one_mul,Nat.cast_add]
      rw [show (m:ℝ)+1+1-(l+1) = m+1-l by ring,show (m:ℝ)+1+1=m+2 by ring]
      field_simp;ring

def left (h r : ℕ) := Real.sqrt (beta h r)
def right (h m r : ℕ) := beta m r / left h r

theorem count (S : Finset X) (f : ℕ → ℝ) :
    ∑ R ∈ S.powerset,f R.card = ∑ r ∈ range (S.card+1),(S.card.choose r:ℝ)*f r := by
  rw [sum_powerset]
  exact sum_congr rfl fun r _ => by rw [sum_powersetCard,nsmul_eq_mul]

theorem left_sum (S : Finset X) (hs : S.card ≤ h) :
    ∑ R ∈ S.powerset,left h R.card * left h R.card = (h+1-S.card:ℝ)⁻¹ := by
  simp only [left,Real.mul_self_sqrt (beta_nonneg _ _)]
  rw [count S (beta h),beta_sum hs]

theorem mixed_sum (S : Finset X) (hs : S.card ≤ h) (hm : h ≤ m) :
    ∑ R ∈ S.powerset,left h R.card * right h m R.card = (m+1-S.card:ℝ)⁻¹ := by
  rw [←beta_sum (hs.trans hm),←count S (beta m)]
  refine sum_congr rfl fun R hr => ?_
  have hp : 0 < left h R.card := Real.sqrt_pos.mpr
    (beta_pos ((card_le_card (mem_powerset.mp hr)).trans hs))
  rw [right,mul_div_cancel₀ _ hp.ne']

theorem right_term (h m r : ℕ) :
    (m.choose r:ℝ)*(right h m r*right h m r) =
      (h.choose r:ℝ)*beta m r*((h+1:ℝ)/(m+1)) := by
  by_cases hm : m.choose r=0
  · simp [right,beta,hm]
  by_cases hh : h.choose r=0
  · simp [right,left,beta,hh]
  rw [right,div_mul_div_comm,left,Real.mul_self_sqrt (beta_nonneg _ _)]
  unfold beta
  field_simp

theorem right_sum (S : Finset X) (hs : S.card=m) (hm : h ≤ m) :
    ∑ R ∈ S.powerset,right h m R.card * right h m R.card =
      (m+1-h:ℝ)⁻¹*((h+1:ℝ)/(m+1)) := by
  rw [count S (fun r => right h m r * right h m r),hs]
  simp only [right_term,←sum_mul]
  rw [←beta_sum hm]
  congr 1
  symm
  exact sum_subset (range_mono (by omega)) fun i _ hi => by
    rw [mem_range] at hi
    simp [Nat.choose_eq_zero_of_lt (by omega : h < i)]

end DirectProduct.Majority
