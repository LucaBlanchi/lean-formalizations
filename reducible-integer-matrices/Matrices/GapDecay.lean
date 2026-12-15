module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section


namespace Matrices
open Real Filter

theorem exp_log_half_mul {T : ℝ} (hT : 0 < T) : exp (-(log T/2))*T = exp (log T/2) := by
  calc
    _ = exp (-(log T/2))*exp (log T) := by rw [exp_log hT]
    _ = exp (-(log T/2)+log T) := (exp_add _ _).symm
    _ = _ := by congr 1; ring

theorem log_inv_le_half_exp {T : ℝ} (hT : 0 < T) : log T*T⁻¹ ≤ 2*exp (-(log T/2)) := by
  have h := log_le_rpow_div hT.le (by norm_num : (0:ℝ)<1/2)
  have he : T^((1:ℝ)/2)/(1/2) = 2*exp (log T/2) := by
    rw [rpow_def_of_pos hT]
    rw [show log T*((1:ℝ)/2) = log T/2 by ring]
    ring
  rw [he] at h
  apply le_of_mul_le_mul_right _ hT
  rw [mul_assoc,inv_mul_cancel₀ hT.ne',mul_one,mul_assoc,exp_log_half_mul hT]
  exact h

/-- Both discarded-gap errors are smaller than any fixed square-root logarithmic exponential. -/
theorem gap_tail_decay {η b : ℝ} (hη : 0 < η) (hb : 0 < b) :
    ∀ᶠ T : ℝ in atTop, log T*T⁻¹+exp (-η*log T) ≤ 3*exp (-b*sqrt (log T)) := by
  let M := max 1 (max ((2*b)^2) ((b/η)^2))
  filter_upwards [eventually_ge_atTop (exp M),eventually_ge_atTop (1:ℝ)] with T ht hT
  have htpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hl := log_nonneg hT
  have hM : M ≤ log T := by
    have h := log_le_log (exp_pos M) ht
    rwa [log_exp] at h
  have hs : 2*b ≤ sqrt (log T) :=
    (le_sqrt (by positivity) hl).mpr ((le_max_of_le_right (le_max_left ..)).trans hM)
  have hs' : b/η ≤ sqrt (log T) :=
    (le_sqrt (by positivity) hl).mpr ((le_max_of_le_right (le_max_right ..)).trans hM)
  have hhalf : b*sqrt (log T) ≤ log T/2 := by
    nlinarith [sq_sqrt hl]
  have hfull : b*sqrt (log T) ≤ η*log T := by
    have h := (div_le_iff₀ hη).mp hs'
    have he := mul_le_mul_of_nonneg_right h (sqrt_nonneg (log T))
    nlinarith [sq_sqrt hl]
  have h1 := exp_le_exp.mpr (neg_le_neg hhalf)
  have h2 := exp_le_exp.mpr (neg_le_neg hfull)
  have h3 := log_inv_le_half_exp htpos
  simp only [neg_mul] at *
  nlinarith

end Matrices
