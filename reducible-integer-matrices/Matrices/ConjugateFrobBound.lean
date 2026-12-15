module

public import Matrices.ProductEntryBound

@[expose] public section


namespace Matrices

theorem triple_frob_bound {n : ℕ} (G A H : Matrix (Fin n) (Fin n) ℝ)
    {d T e : ℝ} (hd : 0 ≤ d) (hT : 0 ≤ T) (he : 0 ≤ e)
    (hG : ∀ i j, |G i j| ≤ d) (hA : ∀ i j, |A i j| ≤ T)
    (hH : ∀ i j, |H i j| ≤ e) :
    frob (G*A*H) ≤ (n:ℝ)^3*d*e*T := by
  have h := frob_le_of_entries (by positivity)
    (triple_entry_bound G A H hd hT he hG hA hH)
  simp only [Fintype.card_fin, ← pow_two, Real.sqrt_sq (Nat.cast_nonneg n)] at h
  exact h.trans (le_of_eq (by ring))

theorem averaging_conjugate_frob {n : ℕ} (G A : Matrix (Fin n) (Fin n) ℝ)
    {T : ℝ} (hT : 0 ≤ T) (hG : ∀ i j, |G i j| ≤ 2)
    (hA : ∀ i j, |A i j| ≤ T) (hi : ∀ i j, |G⁻¹ i j| ≤ 2) :
    frob (G*A*G⁻¹) ≤ 4*(n:ℝ)^3*T := by
  exact (triple_frob_bound G A G⁻¹ (by norm_num) hT (by norm_num) hG hA hi).trans
    (le_of_eq (by ring))

open scoped Matrix.Norms.Elementwise in
theorem averaging_conjugate_norm {n : ℕ} (G A : Matrix (Fin n) (Fin n) ℝ)
    {T : ℝ} (hT : 0 ≤ T) (hG : ‖G‖ < 2) (hi : ‖G⁻¹‖ < 2)
    (hA : ∀ i j, |A i j| ≤ T) : frob (G*A*G⁻¹) ≤ 4*(n:ℝ)^3*T := by
  refine averaging_conjugate_frob G A hT ?_ hA ?_
  · intro i j
    rw [← Real.norm_eq_abs]
    exact (Matrix.norm_entry_le_entrywise_sup_norm G).trans hG.le
  · intro i j
    rw [← Real.norm_eq_abs]
    exact (Matrix.norm_entry_le_entrywise_sup_norm G⁻¹).trans hi.le
end Matrices
