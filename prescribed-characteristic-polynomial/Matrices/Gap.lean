module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith

@[expose] public section


namespace Matrices

/-- A shortest vector and a size-reduced lift force the adjacent
Gram–Schmidt lengths to differ by at most a factor 2/√3 downwards. -/
theorem projection_gap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x p : E} {t : ℝ} (hxp : inner ℝ x p = 0) (ht : |t| ≤ 1 / 2)
    (hx : ‖x‖ ≤ ‖p + t • x‖) :
    Real.sqrt 3 / 2 * ‖x‖ ≤ ‖p‖ := by
  have hp : inner ℝ (t • x) p = 0 := by rw [real_inner_smul_left, hxp, mul_zero]
  have hs := pow_le_pow_left₀ (norm_nonneg x) hx 2
  rw [add_comm p, norm_add_sq_real, hp, mul_zero, add_zero,
    norm_smul, Real.norm_eq_abs, mul_pow] at hs
  have ht' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg t) ht 2)
    (sq_nonneg ‖x‖)
  apply le_of_sq_le_sq _ (norm_nonneg p)
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
  linarith

end Matrices
