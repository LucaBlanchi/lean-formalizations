module

public import Proofs.BiasReplace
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

def cost (A : Mat ι) := diagEnergy A + energy A
def diffCost (A V : Mat ι) :=
  (∑ i, 2*inner ℝ (A i i) (V i i)) + ∑ i, ∑ j, tangent4 (A i j) (V i j)
def extra (A V : Mat ι) :=
  diagEnergy V + ∑ i, ∑ j, (10*‖A i j‖^2 * ‖V i j‖^2 + 2*‖V i j‖^4)

omit [DecidableEq ι] in
theorem diag_nonneg (A : Mat ι) : 0 ≤ diagEnergy A := sum_nonneg fun _ _ => sq_nonneg _
omit [DecidableEq ι] in
theorem energy_nonneg (A : Mat ι) : 0 ≤ energy A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
omit [DecidableEq ι] in
theorem cost_nonneg (A : Mat ι) : 0 ≤ cost A := add_nonneg (diag_nonneg A) (energy_nonneg A)
omit [DecidableEq ι] in
theorem cost_remainder (A V : Mat ι) :
    cost (A+V) - cost A ≤ diffCost A V + extra A V := by
  have hh := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ)
    (fun j _ => fourth_estimate (A i j) (V i j)))
  simp only [sum_add_distrib,sum_sub_distrib] at hh
  unfold cost diffCost extra diagEnergy energy tangent4
  simp only [Matrix.add_apply,sum_add_distrib]
  have hd : (∑ i, ‖A i i + V i i‖^2) = (∑ i, ‖A i i‖^2) + (∑ i, 2*inner ℝ (A i i) (V i i)) +
      ∑ i, ‖V i i‖^2 := by simp only [norm_add_sq_real,sum_add_distrib]
  linarith only [hh,hd]

omit [DecidableEq ι] in
theorem diff_sum (A V : Mat ι) (D : ι → Mat ι) (q : ℝ) :
    q*diffCost A V + (∑ k, diffCost A (D k)) = diffCost A ((q:ℂ) • V + ∑ k, D k) := by
  unfold diffCost tangent4
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,←Complex.real_smul,
    inner_add_right,real_inner_smul_right,inner_sum,sum_add_distrib,mul_add,Finset.mul_sum]
  rw [sum_comm (f:=fun k i => 2 * inner ℝ (A i i) (D k i i)),
      sum_comm (f:=fun k i => ∑ j, 4*‖A i j‖^2 * inner ℝ (A i j) (D k i j))]
  simp only [mul_left_comm q]
  rw [add_add_add_comm]
  congr 2
  exact sum_congr rfl fun _ _ => sum_comm

theorem diff_bound (A V : Mat ι) (h : ‖A‖ ≤ C) :
    diffCost A (A+V) ≤ (4+2*C^2)*cost A + 3*fro V := by
  have hd (i : ι) : 2*inner ℝ (A i i) ((A+V) i i) ≤ 3*‖A i i‖^2 + ‖V i i‖^2 := by
    rw [Matrix.add_apply,inner_add_right,real_inner_self_eq_norm_sq]
    have hh := sq_nonneg ‖A i i - V i i‖
    rw [norm_sub_sq_real] at hh
    linarith
  have he (i j : ι) : tangent4 (A i j) ((A+V) i j) ≤ (4+2*C^2)*‖A i j‖^4 + 2*‖V i j‖^2 := by
    rw [tangent4,Matrix.add_apply,inner_add_right,real_inner_self_eq_norm_sq]
    have hh := (le_abs_self _).trans ((abs_real_inner_le_norm (A i j) (V i j)).trans
      (mul_le_mul_of_nonneg_right ((entry _ _ _).trans h) (norm_nonneg _)))
    linarith only [sq_nonneg (C*‖A i j‖^2-‖V i j‖),mul_le_mul_of_nonneg_left hh (sq_nonneg ‖A i j‖)]
  have hh := sum_le_sum (s:=univ) fun i _ => hd i
  have hf := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => he i j
  simp only [sum_add_distrib,←Finset.mul_sum] at hh hf
  have hg : diagEnergy V ≤ fro V := sum_le_sum fun i _ => single_le_sum
    (f:=fun j => ‖V i j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have hc : 3*diagEnergy A ≤ (4+2*C^2)*diagEnergy A :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg C]) (diag_nonneg _)
  unfold diffCost cost diagEnergy energy fro at *
  rw [←Finset.mul_sum]
  linarith only [hh,hf,hg,hc]

end Bias

end ManovaMoments
