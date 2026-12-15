module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section


/-! Entry bounds after undoing the two upper triangular factors (§2). -/
namespace Matrices

open Finset

theorem triangular_entry {n : ℕ} (a : Fin n → ℝ)
    {D L M : ℝ} (ha : ∀ i, 0 < a i) (hD : 0 ≤ D) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hgap : ∀ i j, i ≤ j → a i / a j ≤ M)
    {U Y V : Matrix (Fin n) (Fin n) ℝ}
    (hu : U.IsUpperTriangular) (hv : V.IsUpperTriangular)
    (hU : ∀ i j, |U i j| ≤ D) (hV : ∀ i j, |V i j| ≤ D)
    (hY : ∀ p q, |Y p q| ≤ L * (a q / a p)) (i j : Fin n) :
    |(U * Y * V) i j| ≤ (n : ℝ)^2 * D^2 * L * M^2 * (a j / a i) := by
  have hi := ha i
  have hj := ha j
  have hterm (p q : Fin n) :
      |U i p * Y p q * V q j| ≤ D^2 * L * M^2 * (a j / a i) := by
    rcases lt_or_ge p i with hp | hp
    · rw [hu hp, zero_mul, zero_mul, abs_zero]
      positivity
    rcases lt_or_ge j q with hq | hq
    · rw [hv hq, mul_zero, abs_zero]
      positivity
    have hp' := ha p
    have hq' := ha q
    have hratio : a q / a p ≤ M^2 * (a j / a i) := by
      calc
        _ = (a i / a p) * (a q / a j) * (a j / a i) := by field_simp
        _ ≤ _ := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hgap i p hp) (hgap q j hq) (by positivity) hM) (by positivity)
    rw [abs_mul, abs_mul]
    have hy := (hY p q).trans (mul_le_mul_of_nonneg_left hratio hL)
    refine (mul_le_mul (mul_le_mul (hU i p) hy (abs_nonneg _) hD)
      (hV q j) (abs_nonneg _) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  calc
    _ ≤ ∑ _q : Fin n, ∑ _p : Fin n, D^2 * L * M^2 * (a j / a i) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => hterm p q)
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Matrices
