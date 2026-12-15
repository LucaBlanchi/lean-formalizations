module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.Ring

@[expose] public section


namespace Matrices

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {C : ℝ}

/-- Entrywise control implies a Euclidean operator bound, also for dimension zero. -/
theorem entry_mulVec_bound (hC : 0 ≤ C) (h : ∀ i j, |A i j| ≤ C)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin x‖ ≤ n * C * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  have row (i : Fin n) : (A.toEuclideanLin x i)^2 ≤ (n : ℝ) * (C^2 * ‖x‖^2) := by
    change (∑ j, A i j * x j)^2 ≤ _
    refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => A i j * x j)).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum _ _ (C^2)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (Nat.cast_nonneg _)
    intro j _
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((h i j).trans (le_abs_self C)))
      (sq_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  ring

theorem entry_operator_bound (hC : 0 ≤ C) (h : ∀ i j, |A i j| ≤ C) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ n * C :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (entry_mulVec_bound hC h)

open scoped Matrix.Norms.Elementwise in
theorem entry_operator_bound_two (h : ‖A‖ < 2) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ 2 * n := by
  rw [mul_comm]
  apply entry_operator_bound (by norm_num)
  intro i j
  rw [← Real.norm_eq_abs]
  exact (Matrix.norm_entry_le_entrywise_sup_norm A).trans h.le

end Matrices
