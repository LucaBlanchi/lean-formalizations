module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic

@[expose] public section

namespace AiMath.Quantum
open Set

/-- The symmetric second derivative of x^r is bounded below at its midpoint. -/
theorem noise_symmetric_negative_power {t a : ℝ} (ht : |t| < 1) (ha : a ≤ 0) :
    2 ≤ (1+t)^a + (1-t)^a := by
  have hp : 0 < 1+t := by rw [abs_lt] at ht; linarith
  have hm : 0 < 1-t := by rw [abs_lt] at ht; linarith
  have hab : 1 ≤ (1+t)^a * (1-t)^a := by
    rw [← Real.mul_rpow hp.le hm.le]
    apply Real.one_le_rpow_of_pos_of_le_one_of_nonpos (mul_pos hp hm) _ ha
    nlinarith [sq_nonneg t]
  have hpn := Real.rpow_pos_of_pos hp a
  have hmn := Real.rpow_pos_of_pos hm a
  nlinarith [sq_nonneg ((1+t)^a - (1-t)^a)]

private theorem noise_derivative_difference {r t : ℝ} (hr : 1 ≤ r) (hr2 : r ≤ 2)
    (ht : 0 ≤ t) (ht1 : t < 1) :
    0 ≤ (1+t)^(r-1) - (1-t)^(r-1) - 2*(r-1)*t := by
  let g : ℝ → ℝ := fun x => (1+x)^(r-1) - (1-x)^(r-1) - 2*(r-1)*x
  have hd (x : ℝ) (hx : x ∈ Icc 0 t) :
      HasDerivAt g ((r-1)*((1+x)^(r-2)+(1-x)^(r-2)-2)) x := by
    have hp : 1+x ≠ 0 := by linarith [hx.1]
    have hm : 1-x ≠ 0 := by linarith [hx.2]
    have h1 := ((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)).rpow_const (p := r-1) (Or.inl hp)
    have h2 := ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).rpow_const (p := r-1) (Or.inl hm)
    have h3 := (hasDerivAt_id x).const_mul (2*(r-1))
    have he : r-1-1 = r-2 := by ring
    simp only [he] at h1 h2
    convert (h1.sub h2).sub h3 using 1 <;> (try funext z) <;> dsimp [g] <;> ring
  have hm : MonotoneOn g (Icc 0 t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    have hx' : |x| < 1 := by
      rw [abs_lt]
      have := interior_subset hx
      change x ∈ Icc 0 t at this
      constructor <;> linarith [this.1,this.2]
    exact mul_nonneg (by linarith) (by linarith [noise_symmetric_negative_power hx' (show r-2 ≤ 0 by linarith)])
  have h := hm ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht
  simpa [g] using h

/-- Taylor's quadratic lower bound for the symmetric pair of real powers. -/
theorem noise_symmetric_power_quadratic {r t : ℝ} (hr : 1 ≤ r) (hr2 : r ≤ 2)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    1 + r*(r-1)/2*t^2 ≤ ((1+t)^r+(1-t)^r)/2 := by
  let f : ℝ → ℝ := fun x => (1+x)^r+(1-x)^r-2-r*(r-1)*x^2
  have hc : Continuous f := by
    fun_prop (disch := positivity)
  have hd (x : ℝ) (hx : x ∈ Ioo 0 1) :
      HasDerivAt f (r*((1+x)^(r-1)-(1-x)^(r-1)-2*(r-1)*x)) x := by
    have hp : 1+x ≠ 0 := by linarith [hx.1]
    have hm : 1-x ≠ 0 := by linarith [hx.2]
    have h1 := ((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)).rpow_const (p := r) (Or.inl hp)
    have h2 := ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).rpow_const (p := r) (Or.inl hm)
    have h3 := ((hasDerivAt_id x).pow 2).const_mul (r*(r-1))
    convert ((h1.add h2).sub_const 2).sub h3 using 1 <;> (try funext z) <;> dsimp [f] <;> ring
  have hm : MonotoneOn f (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hc.continuousOn
      (fun x hx => (hd x (by simpa only [interior_Icc] using hx)).hasDerivWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    exact mul_nonneg (by linarith) (noise_derivative_difference hr hr2 hx.1.le hx.2)
  have h := hm ⟨le_rfl,by norm_num⟩ ⟨ht,ht1⟩ ht
  simp [f] at h
  linarith

/-- The normalized two-point inequality underlying Boolean hypercontractivity. -/
theorem noise_two_point_normalized {r t : ℝ} (hr : 1 ≤ r) (hr2 : r ≤ 2)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (1+(r-1)*t^2)^(r/2) ≤ ((1+t)^r+(1-t)^r)/2 := by
  have hs : -1 ≤ (r-1)*t^2 := by nlinarith [sq_nonneg t]
  have h := rpow_one_add_le_one_add_mul_self hs (show 0 ≤ r/2 by linarith)
    (show r/2 ≤ 1 by linarith)
  have hq := noise_symmetric_power_quadratic hr hr2 ht ht1
  nlinarith

end AiMath.Quantum
