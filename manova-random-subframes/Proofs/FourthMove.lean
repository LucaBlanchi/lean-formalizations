module

public import Proofs.Triangles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {P : Mat ι} {u : ℝ}

def tangent4 (z w : ℂ) : ℝ := 4*‖z‖^2*inner ℝ z w
def jumpCost (u : ℝ) := 10*u^2+2*u^4

omit [Fintype ι] in
theorem triangle_bounds {Z : Mat ι} (hz : ∀ i j, ‖Z i j‖ ≤ 1) (i j k : ι) (hij : i ≠ j) :
    ‖Z i j‖^2 * (‖Z i k‖^2 * ‖Z k j‖^2) ≤ triangle Z i j k ∧
    ‖Z i k‖^4 * ‖Z k j‖^4 ≤ triangle Z i j k := by
  have ha := sq_nonneg ‖Z i k‖
  have hb := sq_nonneg ‖Z k j‖
  have hx := mul_nonneg (edgeCost_pos Z i j) hb
  have hy := mul_nonneg (edgeCost_pos Z i k) hb
  have hw := mul_nonneg (edgeCost_pos Z k j) ha
  have hki : ‖Z i k‖^4 ≤ ‖Z i k‖^2 := by nlinarith [pow_le_one₀ (norm_nonneg _) (hz i k) (n:=2)]
  have hkj : ‖Z k j‖^4 ≤ ‖Z k j‖^2 := by nlinarith [pow_le_one₀ (norm_nonneg _) (hz k j) (n:=2)]
  rw [triangle]
  by_cases hk : i=k
  · subst k
    apply And.intro
    · refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg hx hy))
      rw [edgeCost,ite_eq_right hij];exact le_of_eq (by ring)
    refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg hx hy))
    rw [edgeCost,ite_eq_right hij,mul_comm]
    exact mul_le_mul_of_nonneg_left hki (by positivity)
  refine ⟨le_trans ?_ (le_add_of_nonneg_right hw),le_trans ?_
    ((le_add_of_nonneg_left hx).trans (le_add_of_nonneg_right hw))⟩
  · rw [edgeCost,edgeCost,ite_eq_right hij,ite_eq_right hk]
    nlinarith only [mul_nonneg (sq_nonneg (‖Z i j‖^2-‖Z i k‖^2)) hb,
      mul_nonneg (show 0 ≤ ‖Z i j‖^4+‖Z i k‖^4 by positivity) hb]
  rw [edgeCost,ite_eq_right hk]
  exact mul_le_mul_of_nonneg_left hkj (by positivity)

theorem flow_linear {z : ℂ} (hz : ‖z‖ ≤ 1) {r : ℝ} (hr : 0 ≤ r) (w : ℂ) :
    tangent4 z (-(r:ℂ)*z+w) ≤ 2*‖z‖^4+2*‖w‖^2 := by
  have ht := (le_abs_self _).trans ((abs_real_inner_le_norm z w).trans
    (mul_le_of_le_one_left (norm_nonneg _) hz))
  rw [tangent4,inner_add_right,neg_mul,←Complex.real_smul,inner_neg_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  nlinarith only [sq_nonneg (‖z‖^2-‖w‖),mul_nonneg (sq_nonneg ‖z‖) (sub_nonneg.mpr ht),
    mul_nonneg hr (by positivity : 0 ≤ ‖z‖^4)]

namespace Projection
variable (h : Projection P) (hu : 0 ≤ u)
include h hu

theorem alter_le (b : Bits ι) (k i j : ι) :
    ‖alter P u b k i j‖ ≤ u*(‖Y P u b i k‖*‖Y P u b k j‖) := by
  rw [h.flip hu,norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold rate dormant
  split
  · simpa
  rw [abs_of_nonneg (beta_ge hu (h.y_diag hu b k).1)]
  exact beta_le hu (h.y_diag hu b k).1

theorem alter4 (b : Bits ι) (k i j : ι) (hij : i ≠ j) :
    ‖Y P u (update b k true) i j‖^4 - ‖Y P u b i j‖^4 ≤
      tangent4 (Y P u b i j) (alter P u b k i j) +
      jumpCost u*triangle (Y P u b) i j k := by
  let Z := Y P u b
  let H := alter P u b k i j
  have he : Y P u (update b k true) i j = Z i j + H := by unfold H alter Z;abel
  rw [he]
  refine (fourth_estimate (Z i j) H).trans ?_
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (h.alter_le hu b k i j) 2
  have h4 := pow_le_pow_left₀ (norm_nonneg _) (h.alter_le hu b k i j) 4
  simp only [mul_pow] at h2 h4
  have hg := triangle_bounds (h.y_bound hu b) i j k hij
  unfold H Z tangent4 jumpCost
  linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖Y P u b i j‖),h4,
    mul_le_mul_of_nonneg_left hg.1 (sq_nonneg u),mul_le_mul_of_nonneg_left hg.2 (by positivity : 0 ≤ u^4)]

end Projection
end ManovaMoments
