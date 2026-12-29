module

public import Proofs.Gronwall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

def beta (u e : ℝ) := u/(1+u*e)
def angle (u e : ℝ) := (1+u)*load u e

structure Strand (p u e : ℝ) : Prop where
  hp : 0 < p
  hq : p < 1
  hu : 0 < u
  he : 0 < e
  he' : e < 1

variable {p u e s : ℝ}

theorem beta_ge (hu : 0 ≤ u) (he : 0 ≤ e) : 0 ≤ beta u e := by unfold beta;positivity
theorem beta_le (hu : 0 ≤ u) (he : 0 ≤ e) : beta u e ≤ u :=
  div_le_self hu (le_add_of_nonneg_right (by positivity))

def runE (p u e s : ℝ) := ((1-p)*e+(p-s)*angle u e)/(1-s)
def runU (p u e s : ℝ) := u*((1-p)*e)/((1-p)*e+(p-s)*angle u e)

def slopeU (s u e : ℝ) := beta u e*(1+u)/(1-s)
def slopeE (s u e : ℝ) := -(beta u e*(e*(1-e)))/(1-s)

namespace Strand
variable (h : Strand p u e)
include h

theorem angle_pos : 0 < angle u e := by
  have := h.hu; have := h.he; unfold angle load;positivity

theorem angle_lt : angle u e < 1 := by
  have := h.hu;have := h.he
  rw [angle,load,←mul_div_assoc,div_lt_iff₀ (by positivity)];linarith [h.he']

theorem bound (hs : s ≤ p) : 0 < (1-p)*e+(p-s)*angle u e :=
  add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h.hq) h.he)
    (mul_nonneg (sub_nonneg.mpr hs) h.angle_pos.le)

theorem e_range (hs : s ≤ p) : 0 < runE p u e s ∧ runE p u e s < 1 := by
  have hq := sub_pos.mpr (hs.trans_lt h.hq)
  constructor
  · exact div_pos (h.bound hs) hq
  rw [runE,div_lt_iff₀ hq]
  linarith [mul_lt_mul_of_pos_left h.he' (sub_pos.mpr h.hq),
    mul_le_mul_of_nonneg_left h.angle_lt.le (sub_nonneg.mpr hs)]

theorem u_range (hs : s ≤ p) : 0 < runU p u e s ∧ runU p u e s ≤ u := by
  constructor
  · exact div_pos (mul_pos h.hu (mul_pos (sub_pos.mpr h.hq) h.he)) (h.bound hs)
  rw [runU,div_le_iff₀ (h.bound hs)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hs) h.angle_pos.le)) h.hu.le

theorem angle_id (hs : s ≤ p) : angle (runU p u e s) (runE p u e s) = angle u e := by
  have hq := sub_pos.mpr (hs.trans_lt h.hq)
  have he := (h.e_range hs).1;have hu := (h.u_range hs).1
  rw [angle,load,←mul_div_assoc,div_eq_iff (by positivity)]
  have he' : runU p u e s * runE p u e s = u*((1-p)*e)/(1-s) := by
    have := h.bound hs
    unfold runU runE;field_simp
  rw [add_mul,one_mul,he',runE]
  have hx : angle u e*(1+u*e) = (1+u)*e := by
    have := h.hu;have := h.he;unfold angle load;field_simp
  field_simp
  linarith [congrArg (fun z => z*(1-p)) hx]

theorem finish : runU p u e p = u ∧ runE p u e p = e := by
  have := sub_pos.mpr h.hq;have := h.he
  simp only [runU,runE,sub_self,zero_mul,add_zero]
  constructor <;> field_simp

omit h in
theorem start (p u e : ℝ) : runE p u e 0 = flux p u e := by
  rw [runE,sub_zero,sub_zero,div_one,flux,volume,angle];ring

theorem u_deriv (hs : s ≤ p) :
    HasDerivAt (runU p u e) (slopeU s (runU p u e s) (runE p u e s)) s := by
  let a := angle u e
  have hd := ((hasDerivAt_id' s).const_sub p).mul_const a |>.const_add ((1-p)*e)
  have ht := (hasDerivAt_const s (u*((1-p)*e))).div hd (h.bound hs).ne'
  change HasDerivAt (runU p u e) _ _ at ht
  have hx := (h.e_range hs).1; have hy := (h.u_range hs).1
  have he : beta (runU p u e s) (runE p u e s)*(1+runU p u e s) =
      runU p u e s*a/runE p u e s := by
    unfold a
    rw [←h.angle_id hs,beta,angle,load];field_simp
  have hh := sub_pos.mpr (hs.trans_lt h.hq)
  have hb := h.bound hs
  rw [slopeU,he]
  convert ht using 1
  unfold runU runE a
  field_simp
  ring

theorem e_deriv (hs : s ≤ p) :
    HasDerivAt (runE p u e) (slopeE s (runU p u e s) (runE p u e s)) s := by
  let a := angle u e
  have hd := ((hasDerivAt_id' s).const_sub p).mul_const a |>.const_add ((1-p)*e)
  have hh := sub_pos.mpr (hs.trans_lt h.hq)
  have ht := hd.div ((hasDerivAt_id' s).const_sub 1) hh.ne'
  change HasDerivAt (runE p u e) _ _ at ht
  have hx := (h.e_range hs).1; have hy := (h.u_range hs).1
  have he : -(beta (runU p u e s) (runE p u e s)*(runE p u e s*(1-runE p u e s))) =
      runE p u e s-a := by
    unfold a
    rw [←h.angle_id hs,beta,angle,load];field_simp;ring
  rw [slopeE,he]
  convert ht using 1
  unfold runE a
  field_simp
  ring

end Strand
end ManovaMoments
