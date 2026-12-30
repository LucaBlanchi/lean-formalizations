module

public import Proofs.BiasDrift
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

theorem track_deriv (p t : ℝ) (hs : s < 1) :
    HasDerivAt (track p t) ((1-s)⁻¹*track p t s) s := by
  have hh := sub_pos.mpr hs
  have hh' := (((hasDerivAt_const s (1-p)).div ((hasDerivAt_id' s).const_sub 1) hh.ne').const_mul t)
  convert hh' using 1
  · rfl
  unfold track;field_simp;ring

omit [Fintype ι] in
theorem mask_centre (s : ℝ) (b : Bits ι) : mask s b = mask 0 b - (s:ℂ) • (1:Mat ι) := by
  ext i j
  by_cases hij : i=j
  · subst j;cases hh : b i <;> simp [mask,bit,hh]
  simp [mask,diagonal_apply_ne _ hij,one_apply_ne hij]

theorem mask_deriv (b : Bits ι) (s : ℝ) :
    HasDerivAt (fun x : ℝ => mask x b) (-(1:Mat ι)) s := by
  convert ((hasDerivAt_id' s).ofReal_comp.smul_const (1:Mat ι)).const_sub (mask 0 b) using 1
  · funext x;exact mask_centre _ _
  simp

def scalar (γ p t : ℝ) (z : ℂ) (s : ℝ) := (scale γ:ℂ)*(track p t s*z)

theorem scalar_deriv (γ p t : ℝ) (z : ℂ) (hs : s < 1) :
    HasDerivAt (scalar γ p t z) ((((1-s)⁻¹:ℝ):ℂ)*scalar γ p t z s) s := by
  convert ((track_deriv p t hs).ofReal_comp.mul_const z).const_mul (scale γ:ℂ) using 1
  · rfl
  simp only [scalar,Complex.ofReal_mul];ring

theorem kernel_deriv (P : Mat ι) (γ p t : ℝ) (z : ℂ) (hs : s < 1) (b : Bits ι) :
    HasDerivAt (fun x : ℝ => kernel P γ x (track p t x*z) b)
      (-((((1-s)⁻¹:ℝ):ℂ)*scalar γ p t z s) • (1-mask 0 b)) s := by
  have hh := ((scalar_deriv γ p t z hs).smul (mask_deriv b s)).const_add (centreInv P γ)
  convert hh using 1
  · rfl
  have he : (((1-s)⁻¹:ℝ):ℂ)*(1-s) = 1 := by
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_mul,
      inv_mul_cancel₀ (sub_pos.mpr hs).ne']
  rw [mask_centre s]
  generalize scalar γ p t z s = u
  have hu : u • (-(1:Mat ι)) = ((((1-s)⁻¹:ℝ):ℂ)*(1-s)*u) • (-(1:Mat ι)) := by rw [he,one_mul]
  rw [hu]
  module

theorem core_deriv (hs : s < 1) (h : Regular P γ s (track p t s*z) C) (b : Bits ι) :
    HasDerivAt (fun x => core P γ x (track p t x*z) b)
      (speed (core P γ s (track p t s*z) b) s b) s := by
  have hu := inv_deriv (fun x => kernel P γ x (track p t x*z) b) _
    (kernel_deriv P γ p t z hs b) (h.unit b)
  convert (scalar_deriv γ p t z hs).smul hu using 1
  · rfl
  simp only [speed,core,scalar,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_neg,Matrix.neg_mul,
    neg_smul,neg_neg]
  module

theorem cost_deriv {f : ℝ → Mat ι} {V : Mat ι} (h : HasDerivAt f V s) :
    HasDerivAt (fun x => cost (f x)) (diffCost (f s) V) s := by
  have he (i j : ι) : HasDerivAt (fun x => f x i j) (V i j) s :=
    (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s h
  have hc (i j : ι) : HasDerivAt (fun x => ‖f x i j‖^4) (tangent4 (f s i j) (V i j)) s := by
    convert (he i j).norm_sq.pow 2 using 1
    · funext x;rw [Pi.pow_apply];ring
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,tangent4]
    ring
  exact (HasDerivAt.fun_sum (u:=univ) (fun i _ => (he i i).norm_sq)).add
    (HasDerivAt.fun_sum (u:=univ) (A:=fun i x => ∑ j, ‖f x i j‖^4)
      (A':=fun i => ∑ j, tangent4 (f s i j) (V i j))
      (fun i _ => HasDerivAt.fun_sum fun j _ => hc i j))

end Bias

end ManovaMoments
