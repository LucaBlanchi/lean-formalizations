module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section


/-! Logarithmic coordinates for the radial density. -/
namespace Matrices
open MeasureTheory Set
open scoped ENNReal

theorem radial_log_change (d : ℕ) (F : ℝ → ℝ≥0∞) :
    (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a ^ d) * F a) =
      ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (((d : ℝ) + 1) * t)) * F (Real.exp t) := by
  have he := lintegral_image_eq_lintegral_abs_deriv_mul (f := Real.exp) (f' := Real.exp)
    MeasurableSet.univ (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    Real.exp_injective.injOn (fun a => ENNReal.ofReal (a ^ d) * F a)
  rw [image_univ, Real.range_exp, Measure.restrict_univ] at he
  refine he.trans (lintegral_congr fun t => ?_)
  rw [abs_of_pos (Real.exp_pos t), ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos t).le,
    add_mul, one_mul, Real.exp_add, Real.exp_nat_mul, mul_comm (Real.exp t)]

end Matrices
