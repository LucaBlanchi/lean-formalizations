module

public import Proofs.ProfileCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {u p e : ℝ} {P : Mat ι}

def activeSum (P : Mat ι) (p u : ℝ) := ∑ i, E p (fun b => load u (leave P u i b))
def leaveSum (P : Mat ι) (p u : ℝ) := ∑ i, E p (leave P u i)

def projScale (P : Mat ι) (u : ℝ) := ((Real.sqrt u:ℝ):ℂ) • P

namespace Projection
variable (h : Projection P) (hu : 0 ≤ u)
include h hu

theorem balance (p : ℝ) : rt P = (1-p)*leaveSum P p u + p*(1+u)*activeSum P p u := by
  have he : plusRow P p u * P = plusRow P p u := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [plusRow,of_apply,mean,Finset.sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    have he := congrArg (fun M => M i j) (h.yp u (update b i true))
    rw [Matrix.mul_apply] at he
    simp only [mul_assoc,←Finset.mul_sum,he]
  have hs : rt (P * plusRow P p u) = activeSum P p u := by
    rw [rt,trace_mul_comm,he]
    simp only [trace,Matrix.diag_apply,h.active_mean hu,Complex.re_sum,Complex.ofReal_re,activeSum]
  have hb : rt (bar P p u) = (1-p)*leaveSum P p u+p*activeSum P p u := by
    simp only [rt,trace,Matrix.diag_apply,h.bar_diag hu,Complex.re_sum,Complex.ofReal_re,
      volume,E_add,E_mul,sum_add_distrib,←Finset.mul_sum,activeSum,leaveSum]
  have hj := congrArg rt (h.mean_identity hu p)
  rw [rt_add,rt_smul,hs,hb] at hj
  linarith

theorem proj_ridge (b : Bits ι) : ridge (projScale P u) b = fix P u b := by
  rw [projScale,scaled_ridge _ _ _ hu,signal,ridge_product,h.star,fix]

theorem proj_cross (p : ℝ) : cross p (projScale P u) (projScale P u) = u*activeSum P p u := by
  have he (i : ι) (b : Bits ι) :
      val (projScale P u) (W (projScale P u) (update b i true)) (projScale P u) i =
        u*load u (leave P u i b) := by
    have hh : ((Real.sqrt u:ℝ):ℂ)*((Real.sqrt u:ℝ):ℂ) = u := by exact_mod_cast Real.mul_self_sqrt hu
    rw [val,coord,W,h.proj_ridge hu,projScale,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
      h.star,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hh,Matrix.smul_apply,smul_eq_mul]
    change ((u:ℂ)*Y P u (update b i true) i i).re = _
    rw [h.active_diag hu,←Complex.ofReal_mul,Complex.ofReal_re]
  simp only [cross,he,E_mul,←Finset.mul_sum,activeSum]

theorem fluct_est (hp : Density p) (he : 0 ≤ e) :
    u*fluct P p u e ≤ (1+u)*(leaveSum P p u-Fintype.card ι*e-(1+u*e)^2*
      (activeSum P p u-Fintype.card ι*load u e)) := by
  have hh (i : ι) : u*E p (fun b => (leave P u i b-e)^2) ≤
      (1+u)*(E p (leave P u i)-e-(1+u*e)^2*(E p (fun b => load u (leave P u i b))-load u e)) := by
    have hi := E_mono hp fun b => loss_bound hu he (h.leave_range hu i b).1 (h.leave_range hu i b).2
    simpa only [E_mul,E_sub,E_const] using hi
  have hj := sum_le_sum (s:=univ) (fun i _ => hh i)
  simpa only [←Finset.mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    fluct,leaveSum,activeSum] using hj

end Projection
end ManovaMoments
