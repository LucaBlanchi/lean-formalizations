module

public import Proofs.Bessel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {u p : ℝ} {P : Mat ι}

def bar (P : Mat ι) (p u : ℝ) : Mat ι := of fun i j => mean p (fun b => Y P u b i j)

def drift (P : Mat ι) (p u e : ℝ) : Mat ι := of fun i j =>
  mean p (fun b => ((leave P u i b-e:ℝ):ℂ) * Y P u (update b i true) i j)

def fluct (P : Mat ι) (p u e : ℝ) := ∑ i, E p (fun b => (leave P u i b-e)^2)

def offFourth (A : Mat ι) := ∑ i, ∑ j, if i=j then 0 else ‖A i j‖^4

theorem E_const_bound (hp : Density p) {f : Bits ι → ℝ} {a : ℝ} (h : ∀ b, f b ≤ a) :
    E p f ≤ a := (E_mono hp (g:=fun _ => a) h).trans (E_const ι p a).le

namespace Projection
variable (h : Projection P) (hu : 0 ≤ u) (hp : Density p)
include h hu hp

theorem bar_entry (i j : ι) : ‖bar P p u i j‖ ≤ 1 := by
  rw [bar,of_apply]
  refine (norm_mean hp _).trans (E_const_bound hp fun b => ?_)
  have he := (single_le_sum (f:=fun j => ‖Y P u b i j‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)).trans (h.row_sum hu b i)
  nlinarith [(h.y_diag hu b i).2]

theorem bar_fourth (i j : ι) (hij : i ≠ j) :
    u*‖bar P p u i j‖^2 ≤ (1+u)*diff p (leave P u i) j := by
  have hh (b : Bits ι) : ‖Y P u b i j‖ ≤ ‖Y P u (update b i false) i j‖ := by
    nth_rw 1 [←update_eq_self i b]
    cases b i
    · exact le_rfl
    · exact h.y_ratio_le hu _ _ _
  rw [bar,of_apply]
  refine (mul_le_mul_of_nonneg_left (mean_sq hp _) hu).trans ?_
  rw [←E_mul,diff,←E_mul]
  refine E_mono hp fun b => ?_
  unfold leave
  rw [update_comm (Ne.symm hij),update_comm (Ne.symm hij)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hh b) 2) hu).trans
    (h.y_jump_lower hu (update b i false) i j)

omit h hu in
theorem fluct_pos (e : ℝ) : 0 ≤ fluct P p u e :=
    sum_nonneg fun _ _ => E_pos hp fun _ => sq_nonneg _

theorem off_cost (e : ℝ) :
    p*(1-p)*u^2 * offFourth (bar P p u) ≤ (1+u)^2 * fluct P p u e := by
  unfold offFourth fluct
  rw [Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bessel hp (leave P u i) e) (sq_nonneg _))
  rw [←mul_assoc,Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  split_ifs with hij
  · rw [mul_zero]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) hp.q) (sq_nonneg _)
  have he := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hu (sq_nonneg _)) (h.bar_fourth hu hp i j hij) 2) hp.q
  linarith

theorem drift_cost (e : ℝ) : fro (drift P p u e) ≤ fluct P p u e := by
  refine sum_le_sum fun i _ => ?_
  simp only [drift,of_apply]
  refine (sum_le_sum (fun j (_ : j ∈ univ) => mean_sq hp _)).trans ?_
  rw [←E_sum]
  refine E_mono hp fun b => ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,←Finset.mul_sum]
  exact mul_le_of_le_one_right (sq_nonneg _)
    ((h.row_sum hu _ i).trans (h.y_diag hu _ i).2)

end Projection
end ManovaMoments
