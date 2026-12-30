module

public import Proofs.GaugeMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Scalar estimates for the query growth and the endpoint ratio. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Bend
open Finset Layers Filter Topology
open scoped Classical
variable {x y C s D a : ℝ} {k t : ℕ}

theorem first_ratio (hx : 0 ≤ x) : 1-x ≤ (1+x)*Real.exp (-(2*x)) := by
  let f (z : ℝ) := 1+z-(1-z)*Real.exp (2*z)
  have he (z : ℝ) : HasDerivAt f (1 - (-1 * Real.exp (2*z)+(1-z)*(Real.exp (2*z)*2))) z := by
    have d := hasDerivAt_id' z
    convert (d.const_add 1).sub ((d.const_sub 1).mul (d.const_mul 2).exp) using 1; simp
  have hm : Monotone f := by
    apply monotone_of_deriv_nonneg (fun z => (he z).differentiableAt)
    intro z
    rw [(he z).deriv]
    have h := Real.add_one_le_exp (-(2*z))
    rw [Real.exp_neg,←one_div,le_div_iff₀ (by positivity)] at h
    linarith
  have hh := hm hx
  unfold f at hh
  simp only [mul_zero,Real.exp_zero,add_zero,sub_zero,mul_one,sub_self] at hh
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  linarith

theorem ratio_estimate (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 0 ≤ 1-x-y) :
    1-x-y ≤ (1+x)*Real.exp (-(2*x+y)) := by
  rw [neg_add,Real.exp_add,←mul_assoc]
  have hh : 1-y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
  exact le_trans (by nlinarith : 1-x-y ≤ (1-x)*(1-y))
    (mul_le_mul (first_ratio hx) hh (by linarith) (by positivity))

theorem rate_ge (hC : 1 ≤ C) (hs : 0 ≤ s) : 1 ≤ rate C s := by
  have : 0 ≤ C := by linarith
  unfold rate
  linarith [sq_nonneg s,show 0 ≤ C*s^3 by positivity]

theorem rate_estimate (hC : 1 ≤ C) (hs : 0 ≤ s) :
    rate C s ≤ Real.exp (2*(s+C*s^3)) := by
  have hc : 0 ≤ C := by linarith
  have h := Real.sum_le_exp_of_nonneg (show 0 ≤ 2*s by positivity) 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have hu : 1+C*s^3 ≤ Real.exp (2*C*s^3) := by
    linarith [show 0 ≤ C*s^3 by positivity,Real.add_one_le_exp (2*C*s^3)]
  rw [show 2*(s+C*s^3)=2*s+2*C*s^3 by ring,Real.exp_add]
  refine le_trans ?_ (mul_le_mul h hu (by positivity) (by positivity))
  unfold rate
  linarith [show 0 ≤ (2*s+2*s^2)*(C*s^3) by positivity]

theorem plain_estimate (hC : 1 ≤ C) (x : ℝ) :
    1+C*x^2 ≤ Real.exp (2*(C*x^2)) := by
  have : 0 ≤ C := by linarith
  linarith [Real.add_one_le_exp (2*(C*x^2)),show 0 ≤ C*x^2 by positivity]

variable {X A : Type} [Fintype X] [Nonempty X] {enc : X → Cube A} {F : Vec X}
    (W : Witness enc F D)

theorem Witness.estimate {v : Vec (Word X k)}
    (hs : 0 ≤ s) (hC : 1 ≤ C) (ha : 0 ≤ a)
    (hp : 0 ≤ 1-D*s/2-a*W.gainFactor*s^3)
    (hv : norm2 (tensor (W.gauge a s) k v) ≤ rate C s ^ t*norm2 (tensor (W.gauge a s) k 1)) :
    |mean F v| ≤ Real.exp (t*(s+C*s^3)-k*(D*s+a*W.gainFactor*s^3)) := by
  have hd := W.dp
  have hg := W.gainFactor_pos
  refine Bend.estimate W.hf (W.gauge_self a s) (W.initial a s) (W.final a s) hv hp
    (by positivity) (by linarith [rate_ge hC hs]) (rate_estimate hC hs) ?_
  refine (ratio_estimate (by positivity : 0 ≤ D*s/2) (by positivity : 0 ≤ a*W.gainFactor*s^3) hp).trans ?_
  rw [show 2*(D*s/2)=D*s by ring]

end DirectProduct.Bend
