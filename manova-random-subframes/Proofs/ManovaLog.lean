module

public import Proofs.Capacity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open scoped ComplexOrder
open Matrix Finset

def snr (γ p x : ℝ) := x*(1-p*x) / ((1-p*x/γ)*(1-x))
def logLaw (γ p x : ℝ) := Real.log (1-p*x)/p - Real.log (1-x) - γ/p * Real.log (1-p*x/γ)
def logSlope (γ p x : ℝ) := -(1-p*x)⁻¹ + (1-x)⁻¹ + (1-p*x/γ)⁻¹
def snrSlope (γ p x : ℝ) :=
  ((1-p*x-x*p)*((1-p*x/γ)*(1-x)) - x*(1-p*x)*(-(p/γ)*(1-x)-(1-p*x/γ))) /
    ((1-p*x/γ)*(1-x))^2

variable {γ p x : ℝ}

theorem snr_deriv (h1 : x < 1) (h2 : 0 < 1-p*x/γ) :
    HasDerivAt (snr γ p) (snrSlope γ p x) x := by
  have h := hasDerivAt_id' x
  have h' := (h.const_mul p).const_sub 1
  have h'' := ((h.const_mul p).div_const γ).const_sub 1
  have hd := (h.mul h').div (h''.mul (h.const_sub 1))
    (mul_pos h2 (sub_pos.mpr h1)).ne'
  convert hd using 1
  · rfl
  simp only [snrSlope,mul_one,one_mul,mul_neg,←sub_eq_add_neg,neg_mul,Pi.mul_apply]

theorem log_deriv (hg : 0 < γ) (hp : 0 < p) (h1 : x < 1) (h2 : 0 < 1-p*x/γ)
    (h3 : 0 < 1-p*x) : HasDerivAt (logLaw γ p) (logSlope γ p x) x := by
  have h := hasDerivAt_id' x
  have h' := ((h.const_mul p).const_sub 1).log h3.ne'
  have h'' := (((h.const_mul p).div_const γ).const_sub 1).log h2.ne'
  have hd := ((h'.div_const p).sub ((h.const_sub 1).log (sub_pos.mpr h1).ne')).sub
    (h''.const_mul (γ/p))
  convert hd using 1
  · rfl
  unfold logSlope
  have hh : 1-p*x/γ = (γ-p*x)/γ := by field_simp
  have hv : 0 < γ-p*x := (div_pos_iff_of_pos_right hg).mp (hh ▸ h2 : 0 < (γ-p*x)/γ)
  rw [hh]
  field_simp [(sub_pos.mpr h1).ne',hv.ne']
  ring

theorem log_identity (hg : 0 < γ) (h1 : x < 1) (h2 : 0 < 1-p*x/γ)
    (h3 : 0 < 1-p*x) : logSlope γ p x * snr γ p x = x * snrSlope γ p x := by
  unfold logSlope snr snrSlope
  have hh : 1-p*x/γ = (γ-p*x)/γ := by field_simp
  have hv : 0 < γ-p*x := (div_pos_iff_of_pos_right hg).mp (hh ▸ h2 : 0 < (γ-p*x)/γ)
  rw [hh]
  field_simp [(sub_pos.mpr h1).ne',hv.ne']
  ring

theorem snr_monotone (hg : 0 < γ) (hq : p < 1)
    (hx : 0 < x) (h1 : x < 1) (h2 : 0 < 1-p*x/γ) (h3 : 0 < 1-p*x) :
    0 < snrSlope γ p x := by
  have he := log_identity hg h1 h2 h3
  have hv : 0 < logSlope γ p x := by
    have hu : (1-p*x)⁻¹ < (1-x)⁻¹ :=
      (inv_lt_inv₀ h3 (sub_pos.mpr h1)).mpr (by nlinarith)
    exact add_pos (by linarith) (inv_pos.mpr h2)
  have hy : 0 < snr γ p x := div_pos (mul_pos hx h3) (mul_pos h2 (sub_pos.mpr h1))
  exact pos_of_mul_pos_right (he ▸ mul_pos hv hy : 0 < x * snrSlope γ p x) hx.le

end ManovaMoments
