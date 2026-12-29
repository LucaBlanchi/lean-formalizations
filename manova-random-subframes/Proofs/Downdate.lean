module

public import Proofs.Projection
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {u : ℝ} {P : Mat ι}

def leave (P : Mat ι) (u : ℝ) (i : ι) (b : Bits ι) := (Y P u (update b i false) i i).re

namespace Projection
variable (h : Projection P) (hu : 0 ≤ u)
include h hu

theorem y_right (b : Bits ι) :
    Y P u b + (u:ℂ) • (Y P u b * mask 0 b * P) = P := by
  have he := congrArg Matrix.conjTranspose (h.y_left hu b)
  simpa only [conjTranspose_add,conjTranspose_smul,conjTranspose_mul,Complex.star_def,Complex.conj_ofReal,
    mask_star,h.star,(h.y_pos hu b).isHermitian.eq,Matrix.mul_assoc] using he

theorem y_diff (b a : Bits ι) :
    Y P u b - Y P u a = (u:ℂ) • (Y P u b * (mask 0 a-mask 0 b) * Y P u a) := by
  have hx := congrArg (fun Z => Y P u b * Z) (h.y_left hu a)
  have hy := congrArg (fun Z => Z * Y P u a) (h.y_right hu b)
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,h.py,h.yp,
    ←Matrix.mul_assoc] at hx hy
  rw [Matrix.mul_assoc _ P,h.py] at hy
  rw [mul_sub,sub_mul,smul_sub]
  conv => lhs;rw [←hx];rhs;rw [←hy]
  abel

theorem y_update (b : Bits ι) (i j k : ι) :
    Y P u (update b k false) i j - Y P u (update b k true) i j =
      u*(Y P u (update b k false) i k * Y P u (update b k true) k j) := by
  rw [←Matrix.sub_apply,h.y_diff hu,jump_mask,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,sum_eq_single k]
  · simp
  · intro l _ hl
    rw [mul_single_apply_of_ne _ _ _ _ _ hl,zero_mul]
  · simp

theorem leave_range (i : ι) (b : Bits ι) :
    0 ≤ leave P u i b ∧ leave P u i b ≤ 1 := h.y_diag hu _ _

theorem leave_real (i : ι) (b : Bits ι) :
    Y P u (update b i false) i i = leave P u i b := by
  apply Complex.ext
  · rfl
  exact (Complex.nonneg_iff.mp (h.y_pos hu _).diag_nonneg).2.symm

theorem y_ratio (b : Bits ι) (i j : ι) :
    Y P u (update b i false) i j = ((1+u*leave P u i b:ℝ):ℂ)*Y P u (update b i true) i j := by
  have he := h.y_update hu b i j i
  rw [h.leave_real hu] at he
  rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one,add_mul,one_mul,mul_assoc]
  exact sub_eq_iff_eq_add'.mp he

theorem y_ratio_le (b : Bits ι) (i j : ι) :
    ‖Y P u (update b i true) i j‖ ≤ ‖Y P u (update b i false) i j‖ := by
  have hh := mul_nonneg hu (h.leave_range hu i b).1
  rw [h.y_ratio hu b i j,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)

theorem y_symm (b : Bits ι) (i j : ι) : Y P u b j i = conj (Y P u b i j) := by
  exact (congrArg (fun M => M j i) (h.y_pos hu b).isHermitian.eq).symm

theorem y_jump_lower (b : Bits ι) (i j : ι) :
    u*‖Y P u b i j‖^2 ≤
      (1+u)*((Y P u (update b j false) i i).re-(Y P u (update b j true) i i).re) := by
  have he := h.y_update hu b i i j
  rw [h.y_symm hu (update b j false) j i] at he
  let c := 1+u*leave P u j b
  let z := Y P u (update b j true) j i
  have hc : 1 ≤ c := le_add_of_nonneg_right (mul_nonneg hu (h.leave_range hu j b).1)
  have hc' : c ≤ 1+u := by unfold c;nlinarith [(h.leave_range hu j b).2]
  have hz : ‖Y P u b i j‖ ≤ c*‖z‖ := by
    rw [h.y_symm hu b j i,Complex.norm_conj]
    have hi : ‖Y P u b j i‖ ≤ ‖Y P u (update b j false) j i‖ := by
      nth_rw 1 [←update_eq_self j b]
      cases b j
      · exact le_rfl
      · exact h.y_ratio_le hu _ _ _
    refine hi.trans_eq ?_
    rw [h.y_ratio hu,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact congrArg (fun r : ℝ => r*‖z‖) (abs_of_nonneg (by linarith : 0 ≤ c))
  rw [h.y_ratio hu b j i,map_mul,Complex.conj_ofReal,mul_assoc _ (conj _),
    mul_comm (conj _),Complex.mul_conj,←Complex.sq_norm] at he
  rw [←Complex.sub_re,he]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change _ ≤ (1+u)*(u*(c*‖z‖^2))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) hu).trans ?_
  rw [mul_pow]
  linarith [mul_le_mul_of_nonneg_right hc' (show 0 ≤ u*c*‖z‖^2 from
    mul_nonneg (mul_nonneg hu (by linarith)) (sq_nonneg _))]

end Projection
end ManovaMoments
