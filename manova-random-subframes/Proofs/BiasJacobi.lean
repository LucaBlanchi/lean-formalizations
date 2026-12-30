module

public import Proofs.BiasObserved
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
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

theorem det_origin (H : Mat ι) :
    HasDerivAt (fun z : ℂ => (1+z • H).det) (trace H) 0 := by
  let L := (1 + (Polynomial.X : Polynomial ℂ) • H.map (Polynomial.C : ℂ →+* Polynomial ℂ)).det.divX.divX
  have ha := ((hasDerivAt_id' (0:ℂ)).const_mul (trace H)).const_add 1
  have hb := (L.hasDerivAt 0).mul ((hasDerivAt_id' (0:ℂ)).pow 2)
  simp_rw [Matrix.det_one_add_smul _ H]
  simpa only [Pi.pow_apply,Pi.mul_apply,one_mul,mul_one,Nat.reduceSub,pow_one,zero_pow (by decide : (2:ℕ)≠0),
    mul_zero,add_zero] using ha.fun_add hb

theorem det_deriv (H : Mat ι) (h : IsUnit (1+z • H)) :
    HasDerivAt (fun u : ℂ => (1+u • H).det) ((1+z • H).det * trace ((1+z • H)⁻¹ * H)) z := by
  let M := (1+z • H)
  have he (u : ℂ) : 1+u • H = M * (1+(u-z) • (M⁻¹ * H)) := by
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,←Matrix.mul_assoc,unit_right h,
      Matrix.one_mul,sub_smul]
    unfold M;abel
  have hd : HasDerivAt (fun w : ℂ => (1+w • (M⁻¹ * H)).det) (trace (M⁻¹ * H)) (z-z) := by
    rw [sub_self];exact det_origin _
  convert! (hd.comp (h:=fun w => w-z) z ((hasDerivAt_id' z).sub_const z)).const_mul M.det using 1
  · funext u;rw [he u,Matrix.det_mul];rfl
  · rw [mul_one]

def pencilCost (A : Mat ι) (p : ℝ) (t : ℝ) (b : Bits ι) :=
  -Real.log (pencil A p t b).det.re

theorem Regular.pencilCost_slope (h : Regular P γ p t C) (hf : Flat γ P) (ht : 0 < t)
    (hd : 0 < (pencil (off γ P) p t b).det) :
    HasDerivAt (fun u => pencilCost (off γ P) p u b) ((response P γ p t b).re / t) t := by
  let H := off γ P * mask p b
  let M := (1+(t:ℂ) • H)
  have hu : IsUnit M := h.pencil_unit hf b
  have hd' : 0 < M.det := hd
  rw [Complex.pos_iff] at hd'
  have he : (t:ℂ)*trace (M⁻¹ * H) = -response P γ p t b := by
    have hu' := unit_left hu
    change M⁻¹ * (1+(t:ℂ) • H) = 1 at hu'
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul] at hu'
    rw [h.identity hf b,neg_sub,←smul_eq_mul,←trace_smul,eq_sub_of_add_eq' hu',
      trace_sub,trace_one];rfl
  have hre := congrArg Complex.re he
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.neg_re] at hre
  convert! ((det_deriv H hu).real_of_complex.log hd'.1.ne').neg using 1
  change _ = -((M.det * trace (M⁻¹ * H)).re / M.det.re)
  rw [Complex.mul_re,←hd'.2,zero_mul,sub_zero,mul_div_cancel_left₀ _ hd'.1.ne',
    div_eq_iff ht.ne']
  linarith


end Bias

end ManovaMoments
