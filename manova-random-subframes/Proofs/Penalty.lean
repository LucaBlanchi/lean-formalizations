module

public import Proofs.Rows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments

def tangent (t k x : ℝ) := k*(1+t)*(x-t)/t
def tailored (t k x : ℝ) := 2*t/(t+x)*k*(1-x)
def penalty (t k b : ℝ) := 2 + 4*k*(1+t)/b
def coefficient (t k b x s : ℝ) :=
  2*t/(t+x)*(1+(tailored t k x-t*s)/(t*s+b))

variable {t k b x s a d u : ℝ}

theorem penalty_pos (ht : 0 < t) (hk : 0 < k) (hb : 0 < b) : 0 < penalty t k b := by
  unfold penalty; positivity

theorem shape_lower (ht : 0 < t) (hk : 0 < k) (hx : 0 ≤ x) :
    let a := k*(1-t)
    let d := tailored t k x
    0 ≤ 2*(d-a)+tangent t k x ∧
    (d-a)^2 ≤ k*(1+t)*(2*(d-a)+tangent t k x) := by
  let a := k*(1-t)
  let d := tailored t k x
  have he : 2*(d-a)+tangent t k x = k*(1+t)*(x-t)^2/(t*(t+x)) := by
    unfold a d tailored tangent
    field_simp
    ring
  have hu : d-a = k*(1+t)*(t-x)/(t+x) := by
    unfold a d tailored
    field_simp
    ring
  change 0 ≤ 2*(d-a)+tangent t k x ∧ (d-a)^2 ≤ k*(1+t)*(2*(d-a)+tangent t k x)
  rw [he,hu,div_pow,mul_pow,sub_sq_comm t x]
  refine ⟨by positivity,?_⟩
  rw [←mul_div_assoc,←mul_assoc,sq (k*(1+t))]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith

theorem shape_upper (ht : 0 < t) (hx : 0 ≤ x) (hs : 0 ≤ s) (hb : 0 < b) (k : ℝ) :
    let d := tailored t k x
    let c := coefficient t k b x s
    (d-t*s)^2/(t*s+b) + 2*d ≤ t*s + (2*k*c*(1-x) - c^2*s*x) := by
  let d := tailored t k x
  let Q := t*s
  let z := (d-Q)/(Q+b)
  let c := coefficient t k b x s
  change (d-Q)^2/(Q+b)+2*d ≤ Q+(2*k*c*(1-x)-c^2*s*x)
  have he : c^2*s*x ≤ (1+z)^2*Q := by
    change (2*t/(t+x)*(1+z))^2*s*x ≤ (1+z)^2*(t*s)
    rw [mul_pow,div_pow]
    have h : (2*t)^2/(t+x)^2 * x ≤ t := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg ht.le (sq_nonneg (t-x))]
    linarith [mul_le_mul_of_nonneg_right h (mul_nonneg (sq_nonneg (1+z)) hs)]
  have hu : 2*k*c*(1-x) = 2*d*(1+z) := by
    change 2*k*(2*t/(t+x)*(1+z))*(1-x) = 2*(2*t/(t+x)*k*(1-x))*(1+z)
    ring
  have hQ : 0 ≤ Q := mul_nonneg ht.le hs
  have hz : z*(Q+b)=d-Q := div_mul_cancel₀ _ (by positivity)
  have hv : (d-Q)^2/(Q+b) = (d-Q)*z := by unfold z;rw [←mul_div_assoc,sq]
  rw [hu,hv]
  linarith [congrArg (fun y => y*z) hz,mul_nonneg hb.le (sq_nonneg z)]

theorem square_split (hu : 0 ≤ u) (hb : 0 < b) (ha : 0 ≤ a) (hab : a ≤ b) (d : ℝ) :
    (Real.sqrt u-Real.sqrt b)^2 ≤
    2*((d-u)^2/(u+b))+4*((d-a)^2/b)+4*(b-a) := by
  have he : (Real.sqrt u-Real.sqrt b)^2 ≤ (u-b)^2/(u+b) := by
    have hh : u-b = (Real.sqrt u-Real.sqrt b)*(Real.sqrt u+Real.sqrt b) := by
      nlinarith [Real.sq_sqrt hu,Real.sq_sqrt hb.le]
    rw [le_div_iff₀ (by positivity),hh,mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    nlinarith [Real.sq_sqrt hu,Real.sq_sqrt hb.le,
      mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg b)]
  apply he.trans
  have hi : (u-b)^2 ≤ 2*(d-u)^2+4*(d-a)^2+4*(b-a)^2 := by
    linarith [sq_nonneg (2*d-u-b),sq_nonneg (2*a-d-b)]
  apply (div_le_div_of_nonneg_right hi (by positivity : 0 ≤ u+b)).trans
  simp only [add_div,mul_div_assoc]
  have h : (b-a)^2/(u+b) ≤ b-a := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (add_nonneg hu ha)]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (sq_nonneg _) hb (by linarith)) (by norm_num)))
      (mul_le_mul_of_nonneg_left h (by norm_num))

end ManovaMoments
