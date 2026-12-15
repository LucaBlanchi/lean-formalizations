module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section


namespace Matrices

/-- Pair the two entries on opposite sides of the diagonal. The factor M
bounds the ratio of the two Gram–Schmidt lengths. -/
theorem opposite_entries_scaled {b T M D : ℝ} (hb : 0 < b) (hbM : b ≤ M)
    (hT : 1 ≤ T) (hD : 1 ≤ D) :
    b * (1 + D*T/b) * (1 + D*T*b) ≤
      (M + D) * (1 + D) * T^2 * max (1/T) b := by
  have htp : 0 < T := by linarith
  have hdp : 0 < D := by linarith
  have hmp : 0 < M := hb.trans_le hbM
  have h₁ : b * (1 + D*T/b) ≤ (M + D) * T := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ hb.ne', add_mul]
    exact add_le_add_left (hbM.trans (le_mul_of_one_le_right hmp.le hT)) _
  have h₂ : 1 + D*T*b ≤ (1+D)*T*max (1/T) b := by
    rw [add_mul, one_mul, add_mul]
    have h₃ : 1 ≤ T * max (1/T) b := by
      rw [mul_comm T, ← div_le_iff₀ htp]
      exact le_max_left _ _
    exact add_le_add h₃ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  calc
    _ ≤ ((M + D) * T) * ((1+D)*T*max (1/T) b) :=
      mul_le_mul h₁ h₂ (by positivity) (by positivity)
    _ = _ := by ring

theorem opposite_entries {b T M : ℝ} (hb : 0 < b) (hbM : b ≤ M)
    (hT : 1 ≤ T) :
    b * (1 + T/b) * (1 + T*b) ≤
      (M + 1) * 2 * T^2 * max (1/T) b := by
  simpa only [one_mul, one_add_one_eq_two] using
    opposite_entries_scaled hb hbM hT (le_refl (1 : ℝ))

end Matrices
