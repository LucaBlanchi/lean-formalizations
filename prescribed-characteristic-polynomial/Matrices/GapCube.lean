module

public import Matrices.GapIntegral
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section


namespace Matrices

open Real MeasureTheory

/-- On a product of gap intervals the weight factors exactly. -/
theorem gap_box_integral {n : ℕ} (T : ℝ) (s : Fin n → Set ℝ) :
    (∫ v : Fin n → ℝ in Set.univ.pi s, ∏ i, max T⁻¹ (exp (-v i))) =
      ∏ i, ∫ t in s i, max T⁻¹ (exp (-t)) := by
  rw [volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod
    (fun (_ : Fin n) (t : ℝ) => max T⁻¹ (exp (-t)))

/-- §2. Integrating out all n internal gaps costs a constant independent of T. -/
theorem gap_cube_uniform (n : ℕ) {T c₁ c₂ : ℝ} (hT : 1 ≤ T) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) :
    (∫ v : Fin n → ℝ in Set.univ.pi (fun _ => Set.Icc (-c₁) (c₂ * log T)),
        ∏ i, max T⁻¹ (exp (-v i))) ≤ (c₁ + c₂ + exp c₁)^n := by
  rw [gap_box_integral, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (integral_nonneg fun _ => (exp_pos _).le.trans (le_max_right ..))
    (gap_integral_uniform hT h₁ h₂) n

/-- §5. Truncating one gap preserves the one-dimensional tail estimate. -/
theorem gap_cube_tail {n : ℕ} (j : Fin n) {T c₁ c₂ a : ℝ}
    (hT : 1 ≤ T) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (ha : 0 ≤ a) :
    (∫ v : Fin n → ℝ in Set.univ.pi
        (fun i => Set.Icc (if i = j then a else -c₁) (c₂ * log T)),
        ∏ i, max T⁻¹ (exp (-v i))) ≤
      (c₂ * log T * T⁻¹ + exp (-a)) * (c₁ + c₂ + exp c₁)^(n-1) := by
  rw [gap_box_integral, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ite_eq_left rfl]
  apply mul_le_mul (gap_integral_tail hT h₂ ha)
  · have hh := Finset.prod_le_prod₀ (s := Finset.univ.erase j)
      (f := fun i => ∫ t in Set.Icc (if i = j then a else -c₁) (c₂ * log T),
        max T⁻¹ (exp (-t)))
      (g := fun _ => c₁ + c₂ + exp c₁)
      (fun _ _ => integral_nonneg fun _ => (exp_pos _).le.trans (le_max_right ..))
      (fun i hi => by
        rw [ite_eq_right (Finset.mem_erase.mp hi).1]
        exact gap_integral_uniform hT h₁ h₂)
    simpa only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin] using hh
  · exact Finset.prod_nonneg fun _ _ =>
      integral_nonneg fun _ => (exp_pos _).le.trans (le_max_right ..)
  · exact add_nonneg
      (mul_nonneg (mul_nonneg h₂ (log_nonneg hT)) (inv_nonneg.mpr (zero_le_one.trans hT)))
      (exp_pos _).le

end Matrices
