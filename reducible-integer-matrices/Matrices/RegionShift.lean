module

public import Matrices.Region
public import Mathlib.Tactic.Linarith

@[expose] public section


namespace Matrices

/-- A diagonal perturbation bounded by the original radius at most doubles it,
for both the box and the Frobenius ball. -/
theorem inRegion_shift {n : ℕ} {b : Body} {T : ℝ} {A : Mat n}
    (hA : InRegion b T A) (i : Fin n) (t : ℤ) (ht : |(t : ℝ)| ≤ T) :
    InRegion b (2*T) (A + Matrix.single i i (t : ℚ)) := by
  let B : Mat n := Matrix.single i i (t : ℚ)
  constructor
  · intro j k
    obtain ⟨z, hz, hzb⟩ := hA.1 j k
    have hB : ∃ w : ℤ, B j k = w ∧ |(w : ℝ)| ≤ T := by
      by_cases hj : i = j
      · subst j
        by_cases hk : i = k
        · subst k
          exact ⟨t, by simp [B], ht⟩
        · exact ⟨0, by simp [B, hk],
            by simpa using (abs_nonneg _).trans ht⟩
      · exact ⟨0, by simp [B, hj],
          by simpa using (abs_nonneg _).trans ht⟩
    obtain ⟨w, hw, hwb⟩ := hB
    refine ⟨z+w, ?_, ?_⟩
    · change A j k + B j k = _
      rw [hz, hw, Int.cast_add]
    · rw [Int.cast_add, two_mul]
      exact (abs_add_le _ _).trans (add_le_add hzb hwb)
  · intro hball
    have hB : ∑ j, ∑ k, (B j k : ℝ)^2 = (t : ℝ)^2 := by
      simp [B, Matrix.single_apply, ite_and, apply_ite, ite_pow]
    have ht2 : (t : ℝ)^2 ≤ T^2 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) ht 2
    change ∑ j, ∑ k, ((A j k + B j k : ℚ) : ℝ)^2 ≤ _
    calc
      _ ≤ ∑ j, ∑ k, (2 * (A j k : ℝ)^2 + 2 * (B j k : ℝ)^2) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
        rw [Rat.cast_add]
        nlinarith [sq_nonneg ((A j k : ℝ) - (B j k : ℝ))]
      _ ≤ _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hB]
        nlinarith [hA.2 hball]

end Matrices
