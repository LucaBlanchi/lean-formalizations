module

public import Matrices.QuarticCriterion
public import Matrices.QuarticDivisors
public import Matrices.CubicSubpower

@[expose] public section

namespace Matrices.Quartic
open Polynomial Finset
noncomputable section

def invariantBox (T : ℝ) :=
  intInterval (4*T) ×ˢ intInterval ((36*16777216+3*16777216^2)*T^4)

def curveEquation (p q : ℤ) : ℤ[X] :=
  C (-8)*X^3 + (C (-2*p)*X+C (-q))

theorem curveEquation_degree (p q : ℤ) : (curveEquation p q).natDegree = 3 := by
  have hh : (C (-2*p)*X+C (-q)).natDegree ≤ 1 := by compute_degree!
  have hm : (C (-8)*X^3:ℤ[X]).natDegree = 3 := by
    rw [natDegree_C_mul (by decide : (-8:ℤ) ≠ 0),natDegree_X_pow]
  exact (natDegree_add_eq_left_of_natDegree_lt (hh.trans_lt (by rw [hm];decide))).trans hm

theorem curveEquation_eval (b c d : ℤ) :
    (curveEquation (P b d) (Q b c d)).eval b = 27*c^2 := by
  simp only [curveEquation,eval_add,eval_mul,eval_C,eval_pow,eval_X,Q]
  ring

theorem invariantBox_mem {A : IntSquare 4} {T : ℝ} (ht : 0 ≤ T)
    (hb : IntEntryBound T A) : (A.trace,P (quarticB A) (quarticD A)) ∈ invariantBox T := by
  obtain ⟨hb',_,hd⟩ := coefficient_bounds ht hb
  refine mem_product.mpr ⟨mem_intInterval.mpr (quartic_trace_le hb),mem_intInterval.mpr ?_⟩
  have hs := pow_le_pow_left₀ (abs_nonneg _) hb' 2
  rw [sq_abs] at hs
  unfold P
  push_cast
  apply abs_le.mpr
  constructor <;> nlinarith [abs_le.mp hd,sq_nonneg (quarticB A:ℝ)]

theorem invariantBox_card {T : ℝ} (ht : 2 ≤ T) :
    ((invariantBox T).card : ℝ) ≤ 36*(36*16777216+3*16777216^2)*T^5 := by
  rw [invariantBox,card_product,Nat.cast_mul]
  have h₁ := (intInterval_card_bound (show 1 ≤ 4*T by linarith)).2
  have h₂ := (intInterval_card_bound (show 1 ≤ (36*16777216+3*16777216^2)*T^4 by
    linarith [one_le_pow₀ (show 1 ≤ T by linarith) (n := 4)])).2
  exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by ring)

theorem invariantBox_norm {T : ℝ} {w : ℤ × ℤ} (hw : w ∈ invariantBox T) :
    ((-4*w.2^3:ℤ):ℝ) ≤ 4*(36*16777216+3*16777216^2)^3*T^12 := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (mem_intInterval.mp (mem_product.mp hw).2) 3
  push_cast
  calc
    _ ≤ 4*|(w.2:ℝ)^3| := by linarith [neg_le_abs ((w.2:ℝ)^3)]
    _ ≤ _ := by rw [abs_pow];linarith

theorem fiber_card_real {α β : Type*} [DecidableEq β] (s : Finset α) (t : Finset β)
    (f : α → β) (hm : ∀ x ∈ s, f x ∈ t) (k : ℝ)
    (h : ∀ y ∈ t, ((s.filter fun x => f x = y).card : ℝ) ≤ k) :
    (s.card : ℝ) ≤ t.card*k := by
  have hh := sum_fiberwise_of_maps_to (s := s) (t := t) (g := f) hm (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hh
  rw [← hh]
  exact (sum_le_sum h).trans_eq (by simp)

end
end Matrices.Quartic
