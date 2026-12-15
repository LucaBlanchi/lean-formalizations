module

public import Matrices.LocalOrderPrimitive
public import Mathlib.Algebra.MvPolynomial.Degrees

@[expose] public section

namespace Matrices.LocalOrder

open MvPolynomial Finset

variable {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]

theorem determinantForm_degree (M : ι → Matrix n n ℤ) :
    (determinantForm M).totalDegree ≤ Fintype.card n := by
  classical
  unfold determinantForm
  rw [Matrix.det_apply]
  refine totalDegree_finsetSum_le fun σ _ => ?_
  rw [Units.smul_def]
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  refine (sum_le_sum (g := fun _ => 1) ?_).trans_eq (by simp)
  intro j _
  rw [Matrix.sum_apply]
  refine totalDegree_finsetSum_le fun i _ => ?_
  change ((X i : MvPolynomial ι ℤ) * C (M i (σ j) j)).totalDegree ≤ 1
  exact (totalDegree_mul _ _).trans_eq (by rw [totalDegree_X,totalDegree_C])

end Matrices.LocalOrder
