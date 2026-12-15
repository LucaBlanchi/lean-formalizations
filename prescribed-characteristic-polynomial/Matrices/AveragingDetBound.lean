module

public import Matrices.EntryOperatorBound
public import Matrices.DetNormBound
public import Matrices.IntegerIncidenceAverage
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section


namespace Matrices
open Matrix Real

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {C : ℝ}

theorem matrix_abs_det_le_pow (h : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ C) :
    |A.det| ≤ C ^ n := by
  have he := abs_det_le_opNorm A.toEuclideanLin.toContinuousLinearMap
  change |LinearMap.det A.toEuclideanLin| ≤ _ at he
  rw [finrank_euclideanSpace, Fintype.card_fin] at he
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) h n)
  convert he using 2
  rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

theorem matrix_log_det_bound (hu : IsUnit A) (_hC : 1 ≤ C)
    (h : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ C)
    (hi : ‖(A⁻¹).toEuclideanLin.toContinuousLinearMap‖ ≤ C) :
    |log (|A.det|)| ≤ n * log C := by
  have hp := abs_pos.mpr (A.isUnit_iff_isUnit_det.mp hu).ne_zero
  have hh := matrix_abs_det_le_pow hi
  rw [det_nonsing_inv, Ring.inverse_eq_inv, abs_inv] at hh
  rw [← log_pow, abs_le]
  constructor
  · rw [neg_le, ← log_inv]
    exact log_le_log (inv_pos.mpr hp) hh
  · exact log_le_log hp (matrix_abs_det_le_pow h)

open scoped Matrix.Norms.Elementwise

theorem averaging_log_det_bound (hu : IsUnit A) (h : ‖A‖ < 2) (hi : ‖A⁻¹‖ < 2) :
    |log (|A.det|)| ≤ n * log (max 1 (2 * n : ℝ)) :=
  matrix_log_det_bound hu (le_max_left _ _)
    ((entry_operator_bound_two h).trans (le_max_right _ _))
    ((entry_operator_bound_two hi).trans (le_max_right _ _))

theorem integralGLMap_mul_abs_det (A : Matrix (Fin n) (Fin n) ℝ) (γ : GL (Fin n) ℤ) :
    |(A * (integralGLMap n γ).val).det| = |A.det| := by
  rw [det_mul, abs_mul, integralGLMap_abs_det, mul_one]

theorem averaging_translate_log_det_bound (hu : IsUnit A) (h : ‖A‖ < 2) (hi : ‖A⁻¹‖ < 2)
    (γ : GL (Fin n) ℤ) :
    |log (|(A * (integralGLMap n γ).val).det|)| ≤ n * log (max 1 (2 * n : ℝ)) := by
  rw [integralGLMap_mul_abs_det]
  exact averaging_log_det_bound hu h hi

end Matrices
