module

public import Proofs.Residue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {P : Mat ι} {u : ℝ}

def edgeCost (Z : Mat ι) (i j : ι) := if i=j then 0 else ‖Z i j‖^4
def triangle (Z : Mat ι) (i j k : ι) :=
  edgeCost Z i j * ‖Z k j‖^2 + edgeCost Z i k * ‖Z k j‖^2 + edgeCost Z k j * ‖Z i k‖^2

omit [Fintype ι] in
theorem edgeCost_pos (Z : Mat ι) (i j : ι) : 0 ≤ edgeCost Z i j := by
  unfold edgeCost;split;exact le_rfl;positivity

omit [Fintype ι] in
theorem triangle_pos (Z : Mat ι) (i j k : ι) : 0 ≤ triangle Z i j k := by
  unfold triangle
  exact add_nonneg (add_nonneg (mul_nonneg (edgeCost_pos _ _ _) (sq_nonneg _))
    (mul_nonneg (edgeCost_pos _ _ _) (sq_nonneg _))) (mul_nonneg (edgeCost_pos _ _ _) (sq_nonneg _))

omit [DecidableEq ι] in
theorem fourth_estimate (z w : ℂ) :
    ‖z+w‖^4 - ‖z‖^4 ≤ 4*‖z‖^2*inner ℝ z w + 10*‖z‖^2*‖w‖^2 + 2*‖w‖^4 := by
  have ha := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z w) 2
  rw [sq_abs] at ha
  have hb : ‖z+w‖^4 = (‖z‖^2+2*inner ℝ z w+‖w‖^2)^2 := by rw [←norm_add_sq_real];ring
  rw [hb]
  nlinarith only [ha,sq_nonneg (2*inner ℝ z w-‖w‖^2)]

namespace Projection
variable (h : Projection P) (hu : 0 ≤ u)
include h hu

theorem y_row (b : Bits ι) (i : ι) :
    ∑ j, ‖Y P u b i j‖^2 ≤ 1 := (h.row_sum hu b i).trans (h.y_diag hu b i).2

theorem y_col (b : Bits ι) (j : ι) :
    ∑ i, ‖Y P u b i j‖^2 ≤ 1 := by
  simp_rw [h.y_symm hu b j,Complex.norm_conj]
  exact h.y_row hu b j

theorem y_bound (b : Bits ι) (i j : ι) : ‖Y P u b i j‖ ≤ 1 := by
  have hh := (single_le_sum (f:=fun k => ‖Y P u b i k‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)).trans (h.y_row hu b i)
  nlinarith

theorem triangles (b : Bits ι) :
    ∑ i, ∑ j, ∑ k, triangle (Y P u b) i j k ≤ 3*offFourth (Y P u b) := by
  let Z := Y P u b
  have h1 : ∑ i, ∑ j, ∑ k, edgeCost Z i j * ‖Z k j‖^2 ≤ offFourth Z := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [←Finset.mul_sum];exact mul_le_of_le_one_right (edgeCost_pos _ _ _) (h.y_col hu b j)
  have h2 : ∑ i, ∑ j, ∑ k, edgeCost Z i k * ‖Z k j‖^2 ≤ offFourth Z := by
    refine sum_le_sum fun i _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun k _ => ?_
    rw [←Finset.mul_sum];exact mul_le_of_le_one_right (edgeCost_pos _ _ _) (h.y_row hu b k)
  have h3 : ∑ i, ∑ j, ∑ k, edgeCost Z k j * ‖Z i k‖^2 ≤ offFourth Z := by
    simp_rw [sum_comm (f:=fun j k => edgeCost Z k j * ‖Z _ k‖^2)]
    rw [sum_comm]
    refine sum_le_sum fun k _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun j _ => ?_
    rw [←Finset.mul_sum];exact mul_le_of_le_one_right (edgeCost_pos _ _ _) (h.y_col hu b k)
  change ∑ i, ∑ j, ∑ k, triangle Z i j k ≤ 3*offFourth Z
  simp only [triangle,sum_add_distrib];linarith

end Projection
end ManovaMoments
