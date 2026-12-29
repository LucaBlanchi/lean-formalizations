module

public import Proofs.Aggregate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments

def cost (p y : ℝ) := (1-p*y)/(p*(1-y))
def base (γ p ρ y : ℝ) := (1-p*y/γ)*ρ/γ
def gapSlope (γ p ρ e : ℝ) := ρ*p/γ+p+(1-p)/(1-e)^2
def rigidConstant (γ p ρ e : ℝ) :=
  (6+8*(1/(p*(1-e)))/base γ p ρ e)*gapSlope γ p ρ e/base γ p ρ e

variable {γ p ρ e y : ℝ}

theorem cost_pos (hp : 0 < p) (hq : p < 1) (hy : y < 1) : 0 < cost p y :=
  div_pos (sub_pos.mpr (by nlinarith)) (mul_pos hp (sub_pos.mpr hy))

theorem cost_id (hp : 0 < p) (hy : y < 1) :
    cost p y * p * y = p*y + (1-p)*y/(1-y) := by
  unfold cost
  field_simp [(sub_pos.mpr hy).ne']
  ring

theorem base_pos (hg : 0 < γ) (hr : 0 < ρ) (hb : Benchmark γ p ρ e) : 0 < base γ p ρ e :=
  div_pos (mul_pos (sub_pos.mpr ((div_lt_one hg).mpr hb.2.2.1)) hr) hg

theorem base_mono (hg : 0 < γ) (hp : 0 < p) (hr : 0 < ρ) (hy : y ≤ e) :
    base γ p ρ e ≤ base γ p ρ y := by unfold base;gcongr

theorem gap_slope (hg : 0 < γ) (hp : 0 < p) (hq : p < 1) (hr : 0 < ρ)
    (hb : Benchmark γ p ρ e) (hy : y ≤ e) :
    let a := cost p y * (1-(1-p*y/γ))
    0 ≤ (base γ p ρ y - a)*γ ∧ (base γ p ρ y - a)*γ ≤ gapSlope γ p ρ e * (e-y) := by
  have he1 := sub_pos.mpr hb.2.1
  have hy1 := sub_pos.mpr (hy.trans_lt hb.2.1)
  have he : cost p e * p * e = ρ*(1-p*e/γ) := by
    unfold cost
    rw [show (1-p*e)/(p*(1-e))*p*e = e*(1-p*e)/(1-e) by field_simp,
      hb.2.2.2,mul_div_cancel_right₀ _ he1.ne']
  have hu : (base γ p ρ y - cost p y * (1-(1-p*y/γ)))*γ =
      ρ*p/γ*(e-y)+p*(e-y)+(1-p)*(e-y)/((1-e)*(1-y)) := by
    rw [base,sub_mul,div_mul_cancel₀ _ hg.ne',sub_sub_cancel,
      mul_assoc (cost p y),div_mul_cancel₀ _ hg.ne',←mul_assoc (cost p y)]
    have hs : (1-p*y/γ)*ρ = ρ*p/γ*(e-y)+cost p e*p*e := by rw [he];ring
    rw [hs,cost_id hp (hy.trans_lt hb.2.1),cost_id hp hb.2.1]
    have h : (1-p)*e/(1-e) - (1-p)*y/(1-y) = (1-p)*(e-y)/((1-e)*(1-y)) := by
      field_simp;ring
    linarith
  change 0 ≤ (base _ _ _ _ - _)*γ ∧ (base _ _ _ _ - _)*γ ≤ _
  rw [hu]
  have hq' := sub_pos.mpr hq
  have hy' := sub_nonneg.mpr hy
  constructor
  · positivity
  rw [gapSlope,add_mul,add_mul,div_mul_eq_mul_div (1-p)]
  apply add_le_add_right
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

theorem constant_bound (hg : 0 < γ) (hp : 0 < p) (hr : 0 < ρ) (hb : Benchmark γ p ρ e)
    (hy : y ≤ e) (hy' : 0 ≤ y) :
    penalty (1-p*y/γ) (cost p y) (base γ p ρ y) + 4 ≤
      6+8*(1/(p*(1-e)))/base γ p ρ e := by
  have h := base_pos hg hr hb
  have hh := base_mono hg hp hr hy
  have ht : 0 < 1-p*y/γ := sub_pos.mpr ((div_lt_one hg).mpr
    ((mul_le_mul_of_nonneg_left hy hp.le).trans_lt hb.2.2.1))
  have hk : cost p y ≤ 1/(p*(1-e)) := by
    unfold cost
    have := sub_pos.mpr hb.2.1
    exact div_le_div₀ (by norm_num) (by nlinarith) (by positivity) (by gcongr)
  have hn := sub_pos.mpr hb.2.1
  have hz : 1 + (1-p*y/γ) ≤ 2 := by linarith [div_nonneg (mul_nonneg hp.le hy') hg.le]
  have hv : 4*cost p y*(1+(1-p*y/γ)) ≤ 8*(1/(p*(1-e))) := by
    have hm := mul_le_mul_of_nonneg_right hk (show 0 ≤ 1+(1-p*y/γ) by positivity)
    linarith [mul_le_mul_of_nonneg_left hz (show 0 ≤ 1/(p*(1-e)) by positivity)]
  unfold penalty
  linarith [div_le_div₀ (by positivity) hv h hh]

end ManovaMoments
