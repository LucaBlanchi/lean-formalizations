module

public import Proofs.EnergyFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {n : ℕ} {w : ℂ}

def cas (z : ℂ) := z.re+z.im

def realTransform (n : ℕ) (w : ℂ) : Mat (Fin n) :=
  of fun i j => ((cas (dft n w i j):ℝ):ℂ)

theorem cas_mul (z w : ℂ) : cas z * cas w = (z*conj w).re + (z*w).im := by
  simp [cas,Complex.mul_re,Complex.mul_im];ring

theorem cosine_cross (hw : IsPrimitiveRoot w n) (i j : Fin n) :
    (∑ k, dft n w i k * dft n w j k).im = 0 := by
  have hn := (Nat.zero_le _).trans_lt i.isLt
  have hh : ((Real.sqrt n : ℝ):ℂ)^2 = n := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  have he (k : Fin n) : dft n w i k * dft n w j k =
      (w^(i.val+j.val))^k.val / n := by
    simp only [dft,of_apply]
    rw [div_mul_div_comm,←sq,hh,←pow_add,←add_mul,pow_mul]
  simp only [he,←Finset.sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun k => (w^(i.val+j.val))^k) n]
  by_cases h : w^(i.val+j.val) = 1
  · simp [h,div_self (by exact_mod_cast hn.ne' : (n:ℂ) ≠ 0)]
  rw [geom_sum_eq h,←pow_mul,mul_comm (i.val+j.val),pow_mul,hw.pow_eq_one]
  simp

theorem real_unit (hn : 0 < n) (hw : IsPrimitiveRoot w n) :
    realTransform n w * (realTransform n w)ᴴ = 1 := by
  ext i j
  have hh := congrArg (fun M => M i j) (dft_unit hn hw)
  simp only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def] at hh
  simp only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,realTransform,of_apply,
    Complex.conj_ofReal,←Complex.ofReal_mul,←Complex.ofReal_sum,cas_mul,sum_add_distrib,←Complex.re_sum,
    ←Complex.im_sum,hh,cosine_cross hw]
  by_cases h : i=j <;> simp [h,one_apply]

theorem real_small (hw : IsPrimitiveRoot w n) (i j : Fin n) :
    ‖realTransform n w i j‖^2 ≤ 4/n := by
  have hn := (Nat.zero_le _).trans_lt i.isLt
  have ht := dft_norm hw i j
  have hh : ‖dft n w i j‖^2 ≤ 1/n := by
    have hg : (1/(n:ℝ))^2 = 1/(n:ℝ)^2 := by rw [div_pow,one_pow]
    nlinarith [show 0 < 1/(n:ℝ) by positivity,sq_nonneg ‖dft n w i j‖]
  have hc : ‖realTransform n w i j‖ ≤ 2*‖dft n w i j‖ := by
    rw [realTransform,of_apply,Complex.norm_real,Real.norm_eq_abs,cas,two_mul]
    exact (abs_add_le _ _).trans (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _))
  refine (pow_le_pow_left₀ (norm_nonneg _) hc 2).trans ?_
  rw [mul_pow,show (4:ℝ)/n=2^2*(1/n) by ring];exact mul_le_mul_of_nonneg_left hh (by norm_num)

end ManovaMoments
