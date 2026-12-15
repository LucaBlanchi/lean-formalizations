module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

namespace Matrices
open Real Finset

/-- A coarse comparison sufficient for logarithmic losses; no prime-number asymptotics. -/
theorem euler_factor_comparison {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (_hb : 0 ≤ b) (hb' : b < 1) (hab : a ≤ 3*b) :
    (1-a)⁻¹ ≤ ((1-b)⁻¹)^6 := by
  have hpa : 0 < 1-a := by linarith
  have hpb : 0 < 1-b := by linarith
  have hla : log ((1-a)⁻¹) ≤ 2*a := by
    have hl := log_le_sub_one_of_pos (inv_pos.mpr hpa)
    have he : (1-a)⁻¹ - 1 ≤ 2*a := by
      have hm : 0 ≤ a * (1-2*a) := mul_nonneg ha (by linarith)
      have hi : (1-a)⁻¹ ≤ 2*a+1 := (inv_le_iff_one_le_mul₀ hpa).mpr (by nlinarith)
      linarith
    exact hl.trans he
  have hlb : b ≤ log ((1-b)⁻¹) := by
    have hl := log_le_sub_one_of_pos hpb
    rw [log_inv]
    linarith
  apply (log_le_log_iff (inv_pos.mpr hpa) (pow_pos (inv_pos.mpr hpb) 6)).mp
  rw [log_pow]
  nlinarith

end Matrices
