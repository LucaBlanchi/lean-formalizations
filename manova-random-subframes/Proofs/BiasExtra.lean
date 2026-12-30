module

public import Proofs.BiasCost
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

def trio (A : Mat ι) (k i j : ι) := (‖A i j‖^4 + ‖A i k‖^4)*‖A k j‖^2

theorem trio_sum (h : ‖A‖ ≤ C) :
    ∑ k, ∑ i, ∑ j, trio A k i j ≤ 2*C^2*energy A := by
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  have h1 : (∑ k, ∑ i, ∑ j, ‖A i j‖^4 * ‖A k j‖^2) ≤ energy A * C^2 := by
    rw [sum_comm,energy,Finset.sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [sum_comm,Finset.sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((col A j).trans hh) (by positivity)
  have h2 : (∑ k, ∑ i, ∑ j, ‖A i k‖^4 * ‖A k j‖^2) ≤ energy A * C^2 := by
    rw [sum_comm,energy,Finset.sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    refine sum_le_sum fun k _ => ?_
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((row A k).trans hh) (by positivity)
  simp only [trio,add_mul,sum_add_distrib]
  linarith only [h1,h2]

def edgeTax (C : ℝ) := 10*(1+C)^2+2*(1+C)^4*C^2
def tax (C : ℝ) := 2*(1+C)^2 + edgeTax C*(2*C^2)

theorem trio_bound (h : ‖A‖ ≤ C) (k i j : ι) (w : ℂ)
    (hw : ‖w‖ ≤ (1+C)*‖A i k‖*‖A k j‖) :
    10*‖A i j‖^2*‖w‖^2+2*‖w‖^4 ≤ edgeTax C * trio A k i j := by
  have hp := (norm_nonneg _).trans h
  have hh := pow_le_pow_left₀ (norm_nonneg _) hw 2
  have hh' := pow_le_pow_left₀ (norm_nonneg _) hw 4
  have hu := pow_le_pow_left₀ (norm_nonneg _) ((entry A k j).trans h) 2
  have hc : ‖A i j‖^2*‖A i k‖^2 ≤ ‖A i j‖^4 + ‖A i k‖^4 := by
    nlinarith only [sq_nonneg (‖A i j‖^2-‖A i k‖^2), show 0 ≤ ‖A i k‖^2*‖A i j‖^2 by positivity]
  unfold edgeTax trio
  rw [add_mul]
  apply add_le_add
  · linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 10*‖A i j‖^2 by positivity),
      mul_le_mul_of_nonneg_right hc (show 0 ≤ (1+C)^2*‖A k j‖^2 by positivity)]
  linarith only [hh',mul_le_mul_of_nonneg_left hu
    (show 0 ≤ (1+C)^4*‖A i k‖^4*‖A k j‖^2 by positivity),
    show 0 ≤ (1+C)^4*C^2*‖A i j‖^4*‖A k j‖^2 by positivity]

theorem extra_total (h : ‖A‖ ≤ C) (D : ι → Mat ι)
    (hd : ∀ k i j, ‖D k i j‖ ≤ (1+C)*‖A i k‖*‖A k j‖) :
    ∑ k, extra A (D k) ≤ tax C * cost A := by
  have hh (k i : ι) : ‖D k i i‖^2 ≤ (1+C)^2*(‖A i k‖^4 + ‖A k i‖^4) := by
    have hc : ‖A i k‖^2*‖A k i‖^2 ≤ ‖A i k‖^4 + ‖A k i‖^4 := by
      nlinarith only [sq_nonneg (‖A i k‖^2-‖A k i‖^2), show 0 ≤ ‖A i k‖^2*‖A k i‖^2 by positivity]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (hd k i i) 2,
      mul_le_mul_of_nonneg_left hc (sq_nonneg (1+C))]
  have hf : ∑ k, diagEnergy (D k) ≤ 2*(1+C)^2*energy A := by
    refine (sum_le_sum (s:=univ) (fun k _ => sum_le_sum (s:=univ) fun i _ => hh k i)).trans_eq ?_
    simp only [←Finset.mul_sum,sum_add_distrib]
    rw [sum_comm (f:=fun k i => ‖A i k‖^4)]
    unfold energy;ring
  have hp := (norm_nonneg _).trans h
  have he : 0 ≤ edgeTax C := by unfold edgeTax;positivity
  have ht := sum_le_sum (s:=univ) fun k _ => sum_le_sum (s:=univ) fun i _ =>
    sum_le_sum (s:=univ) fun j _ => trio_bound h k i j _ (hd k i j)
  simp only [←Finset.mul_sum] at ht
  unfold extra
  rw [sum_add_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show energy A ≤ cost A from le_add_of_nonneg_left (diag_nonneg A)) (by unfold tax;positivity))
  apply (add_le_add hf (ht.trans (mul_le_mul_of_nonneg_left (trio_sum h) he))).trans_eq
  unfold tax;ring

end Bias

end ManovaMoments
