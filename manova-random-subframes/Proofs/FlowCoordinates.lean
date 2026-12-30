module

public import Proofs.FlowPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Flow
open Filter Topology Bias
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P A : Mat ι} {γ p s C K R a : ℝ} {e u z t : ℂ} {b : Bits ι}

def Law (γ p : ℝ) (u e : ℂ) : Prop :=
  (γ:ℂ) = e + p*u*e*(1-e)/(1+u*e)

def first (p : ℝ) (u e : ℂ) := 1+p*u*(1-e)/(1+u*e)
def last (p : ℝ) (u e : ℂ) := 1+(1-p)*u*e
def step (p : ℝ) (u e : ℂ) := u/(first p u e * last p u e)
def lft (γ p : ℝ) (z : ℂ) := 1-(1-γ)*p*z
def rgt (γ p : ℝ) (z : ℂ) := 1-γ*(1-p)*z
def mid (γ p : ℝ) (z : ℂ) := 1+γ*p*z

structure Coordinates (γ p : ℝ) (u e z : ℂ) : Prop where
  l : lft γ p z ≠ 0
  r : rgt γ p z ≠ 0
  d : mid γ p z ≠ 0
  param : z = u*(lft γ p z*rgt γ p z)
  centre : e = γ*lft γ p z

theorem coordinate_eq (hl : Law γ p u e) (h1 : 1+u*e ≠ 0)
    (hf : first p u e ≠ 0) (hr : last p u e ≠ 0) :
    lft γ p (step p u e) = (first p u e)⁻¹ ∧
    rgt γ p (step p u e) = (last p u e)⁻¹ ∧
    e = γ*lft γ p (step p u e) := by
  have he : (γ:ℂ)=e*first p u e := by
    rw [hl,first];ring
  have hh : (1-(γ:ℂ))*(1+u*e) = (1-e)*last p u e := by
    rw [hl,last,sub_add_eq_sub_sub,sub_mul,div_mul_cancel₀ _ h1];ring
  have h2 : (first p u e-1)*last p u e = (1-(γ:ℂ))*p*u := by
    rw [first,add_sub_cancel_left]
    field_simp
    linear_combination -p*u*hh
  have ha : lft γ p (step p u e) = (first p u e)⁻¹ := by
    rw [lft,step]
    field_simp
    linear_combination h2
  have hb : rgt γ p (step p u e) = (last p u e)⁻¹ := by
    rw [rgt,step,he]
    field_simp
    unfold last;ring
  exact ⟨ha,hb,by rw [ha,he,mul_inv_cancel_right₀ hf]⟩

theorem make_coord (hl : Law γ p u e) (h1 : 1+u*e ≠ 0)
    (hf : first p u e ≠ 0) (hr : last p u e ≠ 0)
    (hd : mid γ p (step p u e) ≠ 0) :
    Coordinates γ p u e (step p u e) := by
  obtain ⟨ha,hb,hc⟩ := coordinate_eq hl h1 hf hr
  refine ⟨by rw [ha];exact inv_ne_zero hf,by rw [hb];exact inv_ne_zero hr,hd,?_,hc⟩
  rw [ha,hb,step,div_eq_mul_inv,mul_inv]


end Flow

end ManovaMoments
