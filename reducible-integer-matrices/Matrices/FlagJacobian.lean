module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Order

@[expose] public section


/-! The cross-block Jacobian in terms of prefix determinants. -/
namespace Matrices
open Finset

theorem flag_jacobian_general {n : ℕ} (d : Fin (n+1) → ℝ) (k : Fin (n+1) → ℕ)
    (hd : ∀ i, d i ≠ 0) :
    (∏ i, ∏ j with i < j, d i ^ k j / d j ^ k i) =
      (∏ i : Fin n, (∏ j with j ≤ i.castSucc, d j) ^ (k i.castSucc + k i.succ)) /
        (∏ i, d i) ^ (∑ i : Fin n, k i.castSucc) := by
  have inv (i : Fin (n+1)) :
      (∏ j with i < j, d j)⁻¹ = (∏ j with j ≤ i, d j) / (∏ j, d j) := by
    have he : (∏ j with i < j, d j) * (∏ j with j ≤ i, d j) = ∏ j, d j := by
      simpa only [not_lt] using prod_filter_mul_prod_filter_not univ (i < ·) d
    rw [eq_div_iff (prod_ne_zero_iff.mpr fun i _ => hd i), ← he,
      inv_mul_cancel_left₀ (prod_ne_zero_iff.mpr fun i _ => hd i)]
  have num : (∏ i, ∏ j with i < j, d i ^ k j) =
      ∏ j, (∏ i with i < j, d i) ^ k j := by
    simp only [← prod_pow]
    simp only [prod_filter]
    rw [prod_comm]
  have den : (∏ i, ∏ j with i < j, d j ^ k i)⁻¹ =
      (∏ i : Fin n, (∏ j with j ≤ i.castSucc, d j) ^ k i.castSucc) /
        (∏ i, d i) ^ (∑ i : Fin n, k i.castSucc) := by
    have hlast : (∏ j with Fin.last n < j, d j ^ k (Fin.last n)) = 1 := by
      simp [not_lt.mpr (Fin.le_last _)]
    rw [Fin.prod_univ_castSucc, hlast, mul_one, ← prod_inv_distrib,
      ← prod_pow_eq_pow_sum, ← prod_div_distrib]
    apply prod_congr rfl
    intro i _
    rw [prod_pow, ← inv_pow, inv, div_pow]
  have hzero : (∏ i with i < (0 : Fin (n+1)), d i) = 1 := by simp
  have heq (j : Fin n) : (∏ i with i < j.succ, d i) = ∏ i with i ≤ j.castSucc, d i := by
    apply prod_congr _ fun _ _ => rfl
    ext i
    simp [Fin.lt_def, Fin.le_def, Nat.lt_succ_iff]
  simp only [prod_div_distrib]
  rw [div_eq_mul_inv, num, den]
  simp only [pow_add, prod_mul_distrib]
  rw [Fin.prod_univ_succ (fun j => (∏ i with i < j, d i) ^ k j)]
  simp only [hzero, one_pow, one_mul, heq]
  rw [← mul_div_assoc, mul_comm]

theorem flag_jacobian {n : ℕ} (d : Fin (n+1) → ℝ) (k : Fin (n+1) → ℕ)
    (h : ∏ i, d i = 1) :
    (∏ i, ∏ j with i < j, d i ^ k j / d j ^ k i) =
      ∏ i : Fin n, (∏ j with j ≤ i.castSucc, d j) ^ (k i.castSucc + k i.succ) := by
  have hd : ∀ i, d i ≠ 0 := fun i =>
    (prod_ne_zero_iff.mp (h ▸ one_ne_zero : (∏ j, d j) ≠ 0)) i (mem_univ i)
  rw [flag_jacobian_general d k hd, h, one_pow, div_one]

end Matrices
