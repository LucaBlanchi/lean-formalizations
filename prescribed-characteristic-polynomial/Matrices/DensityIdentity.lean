module

public import Matrices.PairProduct
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section


namespace Matrices
open Finset

theorem cross_ratio_product {n : ℕ} (a : Fin n → ℝ) :
    (∏ i, ∏ j with i < j, a i / a j) =
      (∏ i, a i ^ (n-1-i.val)) / ∏ i, a i ^ i.val := by
  simp only [prod_div_distrib]
  congr 1
  · apply prod_congr rfl
    intro i _
    have he : univ.filter (i < ·) = Ioi i := by ext j; simp
    rw [prod_const, he, Fin.card_Ioi]
  · have he : (∏ i, ∏ j with i < j, a j) = ∏ j, ∏ i with i < j, a j := by
      simp only [prod_filter]
      rw [prod_comm]
    rw [he]
    apply prod_congr rfl
    intro j _
    have he : univ.filter (· < j) = Iio j := by ext i; simp
    rw [prod_const, he, Fin.card_Iio]

theorem triangular_density_identity {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, a i ≠ 0) :
    (∏ i, a i ^ (n-1-i.val))^2 * (∏ i, a i) =
      (∏ i, a i)^n * ∏ i, ∏ j with i < j, a i / a j := by
  rw [cross_ratio_product, ← prod_pow, ← prod_mul_distrib, ← prod_pow,
    ← prod_div_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← pow_mul, ← pow_succ]
  rw [← mul_div_assoc, ← pow_add, div_eq_mul_inv, ← pow_sub₀ (a i) (ha i) (show i.val ≤ n+(n-1-i.val) by omega)]
  congr 1
  omega
end Matrices
