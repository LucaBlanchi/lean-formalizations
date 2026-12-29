module

public import Proofs.MeanDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

def load (u x : ℝ) := x/(1+u*x)
def volume (p u x : ℝ) := (1-p)*x+p*load u x
def flux (p u x : ℝ) := volume p u x + p*u*load u x


variable {ι : Type} [Fintype ι] [DecidableEq ι] {u p e x : ℝ} {P : Mat ι}

theorem load_diff (hu : 0 ≤ u) (hx : 0 ≤ x) (he : 0 ≤ e) :
    load u x-load u e=(x-e)/((1+u*x)*(1+u*e)) := by
  unfold load
  field_simp
  ring

theorem volume_lip (hp : Density p) (hu : 0 ≤ u) (he : 0 ≤ e) (hx : 0 ≤ x) :
    (volume p u x-volume p u e)^2 ≤ (x-e)^2 := by
  have hh : volume p u x-volume p u e = (x-e)*((1-p)+p/((1+u*x)*(1+u*e))) := by
    rw [volume,volume]
    have := load_diff hu hx he
    have hs := congrArg (fun z => p*z) this; simp only [div_eq_mul_inv] at hs ⊢;linarith
  have hk : 0 ≤ (1-p)+p/((1+u*x)*(1+u*e)) := by
    have := sub_nonneg.mpr hp.2;have := hp.1;positivity
  have hj : (1-p)+p/((1+u*x)*(1+u*e)) ≤ 1 := by
    have hh : 1 ≤ (1+u*x)*(1+u*e) := one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
    linarith [div_le_self hp.1 hh]
  rw [hh,mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hk hj)

theorem flux_fac (hu : 0 ≤ u) (hp : Density p) (he : 0 ≤ e) :
    flux p u e = fac p u e*volume p u e := by
  have hv : volume p u e = (1+(1-p)*u*e)*load u e := by
    unfold volume load
    field_simp
    ring
  rw [flux,fac,add_mul,one_mul]
  congr 1
  rw [hv,←mul_assoc,div_mul_cancel₀ _ (denom hp hu he).ne']

theorem loss_bound (hu : 0 ≤ u) (he : 0 ≤ e) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    u*(x-e)^2 ≤ (1+u)*(x-e-(1+u*e)^2*(load u x-load u e)) := by
  have h : x-e-(1+u*e)^2*(load u x-load u e) = u*(x-e)^2/(1+u*x) := by
    rw [load_diff hu hx he]
    field_simp;ring
  rw [h,←mul_div_assoc,le_div_iff₀ (by positivity)]
  have he' : 1+u*x ≤ 1+u := by nlinarith
  exact (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ u*(x-e)^2)).trans_eq (mul_comm _ _)

namespace Projection
variable (h : Projection P) (hu : 0 ≤ u)
include h hu

theorem active_diag (i : ι) (b : Bits ι) :
    Y P u (update b i true) i i = (load u (leave P u i b) : ℂ) := by
  have ha := (h.leave_range hu i b).1
  have hd : ((1+u*leave P u i b:ℝ):ℂ) ≠ 0 :=
    by exact_mod_cast (by positivity : (1+u*leave P u i b:ℝ) ≠ 0)
  rw [load,Complex.ofReal_div,eq_div_iff hd,mul_comm,←h.y_ratio hu,h.leave_real hu]

theorem bar_diag (p : ℝ) (i : ι) : bar P p u i i =
    (E p (fun b => volume p u (leave P u i b)):ℂ) := by
  rw [bar,of_apply,←mean_smooth p i]
  simp only [mean,E,Complex.ofReal_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [smooth,h.active_diag hu,h.leave_real hu,volume]
  push_cast;ring

theorem active_mean (p : ℝ) (i : ι) :
    plusRow P p u i i = (E p (fun b => load u (leave P u i b)):ℂ) := by
  simp only [plusRow,of_apply,h.active_diag hu,mean,E,Complex.ofReal_sum,Complex.ofReal_mul]

end Projection
end ManovaMoments
