module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section


namespace Matrices

open Real MeasureTheory

/-- Integral of a single internal gap over a nonempty interval. -/
theorem gap_integral_le {T a b : ℝ} (hT : 0 ≤ T) (hab : a ≤ b) :
    (∫ v in Set.Icc a b, max T⁻¹ (exp (-v))) ≤ (b - a) * T⁻¹ + exp (-a) := by
  have hc : Continuous (fun _ : ℝ => T⁻¹) := continuous_const
  have he : Continuous (fun v : ℝ => exp (-v)) := continuous_exp.comp continuous_id.neg
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  calc
    _ ≤ ∫ v in a..b, T⁻¹ + exp (-v) := by
      apply intervalIntegral.integral_mono_on hab ((hc.max he).intervalIntegrable a b)
        ((hc.add he).intervalIntegrable a b)
      intro v _
      exact max_le (le_add_of_nonneg_right (exp_pos _).le)
        (le_add_of_nonneg_left (inv_nonneg.mpr hT))
    _ ≤ _ := by
      rw [intervalIntegral.integral_add (hc.intervalIntegrable a b) (he.intervalIntegrable a b),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_comp_neg exp,
        integral_exp]
      exact add_le_add le_rfl (sub_le_self _ (exp_pos _).le)

/-- §2. The integral is bounded independently of T. -/
theorem gap_integral_uniform {T c₁ c₂ : ℝ} (hT : 1 ≤ T) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) :
    (∫ v in Set.Icc (-c₁) (c₂ * log T), max T⁻¹ (exp (-v))) ≤ c₁ + c₂ + exp c₁ := by
  have ht : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hab := (neg_nonpos.mpr h₁).trans (mul_nonneg h₂ (log_nonneg hT))
  refine (gap_integral_le ht.le hab).trans ?_
  rw [neg_neg, ← div_eq_mul_inv]
  refine add_le_add ((div_le_iff₀ ht).mpr ?_) le_rfl
  linarith [mul_le_mul_of_nonneg_left (log_le_self ht.le) h₂, mul_le_mul_of_nonneg_left hT h₁]

/-- §5. This remains valid if the truncated interval is empty. -/
theorem gap_integral_tail {T c a : ℝ} (hT : 1 ≤ T) (hc : 0 ≤ c) (ha : 0 ≤ a) :
    (∫ v in Set.Icc a (c * log T), max T⁻¹ (exp (-v))) ≤
      c * log T * T⁻¹ + exp (-a) := by
  have ht : 0 ≤ T := zero_le_one.trans hT
  by_cases hab : a ≤ c * log T
  · exact (gap_integral_le ht hab).trans (add_le_add
      (mul_le_mul_of_nonneg_right (sub_le_self _ ha) (inv_nonneg.mpr ht)) le_rfl)
  · rw [Set.Icc_eq_empty_of_lt (lt_of_not_ge hab), setIntegral_empty]
    exact add_nonneg (mul_nonneg (mul_nonneg hc (log_nonneg hT)) (inv_nonneg.mpr ht))
      (exp_pos _).le

end Matrices
