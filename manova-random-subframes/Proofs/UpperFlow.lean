module

public import Proofs.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {P : Mat ι} {u p e : ℝ}

def blowup (p u : ℝ) := Real.exp (ceilingRate u/(1-p)*p)/(1-p)

theorem fluct_formula (P : Mat ι) (p u e : ℝ) :
    (1-p)*fluct P p u e = E p (fun b => defect (Y P u b) e b) := by
  simp only [fluct,defect,Finset.mul_sum,E_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [←E_smooth p i (fun b => dormant b i (((Y P u b i i).re-e)^2)),←E_mul]
  simp [dormant,leave]

namespace Projection
variable (h : Projection P)
include h

theorem starting (p u e : ℝ) :
    parcel P p u e 0 (fun _ => false) = diagCost P (flux p u e)+offFourth P := by
  have hh (t : ℝ) : Y P t (fun _ => false) = P := by
    have hm : mask (ι:=ι) 0 (fun _ => false) = 0 := by simp [mask,bit]
    simp [Y,fix,hm,h.idem]
  rw [parcel,Strand.start,hh,burden,add_comm]
  congr 1
  apply sum_congr rfl; intro i _
  have hx : P i i = ((P i i).re:ℂ) := by
    apply Complex.ext
    · rfl
    have he := h.y_pos (show (0:ℝ) ≤ 0 by norm_num) (fun _ => false)
    rw [hh] at he
    exact (Complex.nonneg_iff.mp he.diag_nonneg).2.symm
  unfold dormant
  nth_rw 2 [hx]
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rfl

theorem transport (hr : Strand p u e) :
    fluct P p u e ≤ blowup p u * (diagCost P (flux p u e)+offFourth P) := by
  let g (s : ℝ) := charge P s (runU p u e s) (runE p u e s)
  have hc : 0 ≤ ceilingRate u := by have := hr.hu; unfold ceilingRate; positivity
  have hh := gronwall_mask hr.hp hr.hq hc (parcel P p u e) g
    (fun s _ b => add_nonneg (offFourth_pos _) (defect_pos _ _ _))
    (fun _ hs b => h.parcel_deriv hs.2 hr b) (fun _ hs b => h.parcel_bound hs.2 hr b)
  rw [h.starting] at hh
  rw [blowup,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hr.hq),mul_comm,fluct_formula]
  apply le_trans _ hh
  refine E_mono ⟨hr.hp.le,hr.hq.le⟩ fun b => ?_
  rw [parcel,hr.finish.1,hr.finish.2,burden]
  exact le_add_of_nonneg_left (offFourth_pos _)

theorem fluct_lower (hu : 0 ≤ u) (hp : Density p) (he : 0 ≤ e) :
    leaveSum P p u-Fintype.card ι*e-(1+u*e)^2*
      (activeSum P p u-Fintype.card ι*load u e) ≤ u*fluct P p u e := by
  have hh (i : ι) : E p (leave P u i)-e-(1+u*e)^2*(E p (fun b => load u (leave P u i b))-load u e) ≤
      u*E p (fun b => (leave P u i b-e)^2) := by
    have hi (x : ℝ) (hx : 0 ≤ x) : x-e-(1+u*e)^2*(load u x-load u e) ≤ u*(x-e)^2 := by
      have hh : x-e-(1+u*e)^2*(load u x-load u e) = u*(x-e)^2/(1+u*x) := by
        rw [load_diff hu hx he];field_simp;ring
      rw [hh]
      exact div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))
    simpa only [E_mul,E_sub,E_const] using E_mono hp fun b => hi _ (h.leave_range hu i b).1
  have hj := sum_le_sum (s:=univ) (fun i _ => hh i)
  simpa only [←Finset.mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    fluct,leaveSum,activeSum] using hj

end Projection
end ManovaMoments
