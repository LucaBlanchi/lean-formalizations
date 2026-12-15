module

public import Matrices.Opposite
public import Matrices.PairProduct
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Positivity

@[expose] public section


namespace Matrices
open Finset

theorem weighted_box {n : ℕ} (a : Fin n → ℝ) {T D M : ℝ} (ha : ∀ i, 0 < a i)
    (hM : ∀ i j, i < j → a i / a j ≤ M) (hT : 1 ≤ T) (hD : 1 ≤ D) :
    (∏ i, ∏ j with i < j, a i / a j) * (∏ i, ∏ j, (1+D*T*(a j / a i))) ≤
    (1+D*T)^n * ∏ i, ∏ j with i < j,
      ((M+D)*(1+D)*T^2*max (1/T) (a i / a j)) := by
  rw [pair_product, mul_left_comm]
  have hd : (∏ i, (1+D*T*(a i / a i))) = (1+D*T)^n := by
    simp [div_self (ha _).ne']
  rw [hd]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← prod_mul_distrib]
  apply prod_le_prod₀
  · intro i _
    apply mul_nonneg
    · exact prod_nonneg fun j _ => div_nonneg (ha i).le (ha j).le
    · exact prod_nonneg fun j _ => by have := ha i; have := ha j; positivity
  intro i _
  rw [← prod_mul_distrib]
  apply prod_le_prod₀
  · intro j _
    have hi := ha i
    have hj := ha j
    positivity
  intro j hj
  rw [← mul_assoc, ← inv_div (a i) (a j), ← div_eq_mul_inv]
  exact opposite_entries_scaled (div_pos (ha i) (ha j)) (hM i j (mem_filter.mp hj).2) hT hD
end Matrices
