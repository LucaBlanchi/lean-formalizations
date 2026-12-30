module

public import Proofs.Numerals
public import Proofs.BiasLink
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Bias
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ p s t y ρ a δ R C : ℝ} {z : ℂ} {A P : Mat ι} {b : Bits ι}

def linear (γ p : ℝ) := (1-γ)*p + γ*(1-p)
def quadratic (γ p : ℝ) := p*(1-p)*γ*(1-γ)
def discriminant (γ p ρ : ℝ) :=
  (γ+linear γ p*ρ)^2 - 4*quadratic γ p*ρ^2
attribute [local instance] twoAtLeastTwo in
def parameter (γ p ρ : ℝ) :=
  2*ρ/(γ+linear γ p*ρ+Real.sqrt (discriminant γ p ρ))
def xOf (γ p ρ : ℝ) := weight γ p (parameter γ p ρ)

theorem weight_deriv (γ p t : ℝ) (ht : 0 < t) :
    HasDerivAt (weight γ p) (2*weight γ p t / t) t := by
  convert! ((hasDerivAt_id' t).pow 2).const_mul (quadratic γ p) using 1
  unfold weight quadratic
  norm_num
  field_simp

namespace Interior
variable (h : Interior γ p t)
include h

theorem inverse_parameter :
    parameter γ p (snr γ p t) = t ∧ 0 < discriminant γ p (snr γ p t) ∧
    0 < γ+linear γ p*snr γ p t+Real.sqrt (discriminant γ p (snr γ p t)) := by
  have ht := h.pos
  have hu := h.rate
  have h1 := sub_pos.mpr h.x
  have hd : γ+linear γ p*snr γ p t = (1+weight γ p t)*(snr γ p t/t) := by
    have hl := h.l
    have hr := h.r
    unfold snr
    field_simp
    unfold linear weight left right
    ring
  have he : discriminant γ p (snr γ p t) = ((1-weight γ p t)*(snr γ p t/t))^2 := by
    rw [discriminant,hd]
    unfold weight quadratic
    field_simp
    ring
  have hp := mul_pos h1 (div_pos hu ht)
  have he' : Real.sqrt (discriminant γ p (snr γ p t)) = (1-weight γ p t)*(snr γ p t/t) := by
    rw [he,Real.sqrt_sq hp.le]
  have hw := h.w
  rw [parameter,he',hd,he]
  refine ⟨?_,by positivity,by positivity⟩
  rw [div_eq_iff (by positivity)]
  field_simp
  ring

theorem x_value : xOf γ p (snr γ p t) = weight γ p t := by rw [xOf,h.inverse_parameter.1]

theorem x_deriv : HasDerivAt (xOf γ p) (2*weight γ p t / elasticity γ p t / snr γ p t) (snr γ p t) := by
  obtain ⟨-,hd,he⟩ := h.inverse_parameter
  have hh : DifferentiableAt ℝ (xOf γ p) (snr γ p t) := by
    have hc : DifferentiableAt ℝ (discriminant γ p) (snr γ p t) := by unfold discriminant;fun_prop
    have hs := hc.sqrt hd.ne'
    unfold xOf parameter weight
    fun_prop (disch := exact he.ne')
  have ha := (hh.hasDerivAt.comp t h.snr_slope).congr_of_eventuallyEq
    (show weight γ p =ᶠ[𝓝 t] xOf γ p ∘ snr γ p from h.near.mono fun _ hi => hi.x_value.symm)
  have hb := ha.unique (weight_deriv γ p t h.pos)
  have ht := h.pos
  have hc := h.rate
  have hf := zero_lt_one.trans_le h.elasticity_ge
  convert! hh.hasDerivAt using 1
  field_simp at hb ⊢
  linarith

end Interior


end Bias

end ManovaMoments
