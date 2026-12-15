module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Matrices.Quartic
open Finset Matrix
noncomputable section

def curveRow (s : ℕ) (x y : ℤ) : Fin (s+s) → ℤ :=
  Fin.append (fun j : Fin s => x^j.val) (fun j : Fin s => x^j.val*y)

def weight (s : ℕ) : Fin (s+s) → ℕ :=
  Fin.append (fun j : Fin s => 2*j.val) (fun j : Fin s => 2*j.val+3)

def curveMatrix (s : ℕ) (z : Fin (s+s) → ℤ × ℤ) : Matrix (Fin (s+s)) (Fin (s+s)) ℤ :=
  Matrix.of fun i => curveRow s (z i).1 (z i).2

theorem weight_sum {s : ℕ} (hs : 0 < s) : (∑ j, weight s j) = s*(2*s+1) := by
  simp only [weight,Fin.sum_univ_add,Fin.append_left,Fin.append_right,sum_add_distrib,
    ← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j => j),mul_comm 2,sum_range_id_mul_two]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  simp only [Nat.succ_sub_one,Nat.succ_eq_add_one]
  ring

theorem order_sum {s : ℕ} (_hs : 0 < s) : (∑ j : Fin (s+s), j.val) = s*(2*s-1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => j)]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by decide)
  rw [sum_range_id_mul_two,← two_mul s]
  ring

theorem row_le {s : ℕ} {R : ℝ} {x y : ℤ} (_hR : 0 ≤ R)
    (hx : |(x:ℝ)| ≤ R^2) (hy : |(y:ℝ)| ≤ R^3) (j : Fin (s+s)) :
    |(curveRow s x y j:ℝ)| ≤ R^(weight s j) := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp only [curveRow,weight,Fin.append_left,Int.cast_pow,abs_pow,pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  · simp only [curveRow,weight,Fin.append_right,Int.cast_mul,Int.cast_pow,abs_mul,abs_pow,
      pow_add,pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx _) hy (abs_nonneg _) (by positivity)

theorem curve_det_bound {s : ℕ} (hs : 0 < s) {R : ℝ} (hR : 0 ≤ R)
    (z : Fin (s+s) → ℤ × ℤ)
    (hz : ∀ i, |((z i).1:ℝ)| ≤ R^2 ∧ |((z i).2:ℝ)| ≤ R^3) :
    |((curveMatrix s z).det:ℝ)| ≤ (Fintype.card (Equiv.Perm (Fin (s+s))) : ℝ)*R^(s*(2*s+1)) := by
  rw [det_apply',Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (σ : Equiv.Perm (Fin (s+s))) (_ : σ ∈ univ) :
      |(((Equiv.Perm.sign σ:ℤ)*∏ i, curveMatrix s z (σ i) i : ℤ):ℝ)| ≤ R^(s*(2*s+1)) := by
    have hu : |((Equiv.Perm.sign σ:ℤ):ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
    rw [Int.cast_mul,abs_mul,hu,one_mul,Int.cast_prod,Finset.abs_prod,← weight_sum hs,
      ← prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => row_le hR (hz (σ i)).1 (hz (σ i)).2 i
  exact (sum_le_sum h).trans_eq (by simp)

end
end Matrices.Quartic
