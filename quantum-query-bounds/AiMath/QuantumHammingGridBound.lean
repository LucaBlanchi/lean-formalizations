module

public import AiMath.QuantumHammingGridCount

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

/-- An actual pointwise/support argument controls all shifted sampled norms;
continuous norm conservation alone is not used. -/
theorem shifted_grid_square_sum_le {N : ℕ} {a b σ M : ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M)
    (hband : ∀ x, g x ≠ 0 → a ≤ x ∧ x ≤ b)
    (hbound : ∀ x, |g x| ≤ M) :
    (∑ j : Fin N, (g ((j.val : ℝ)+σ))^2) ≤ (b-a+1)*M^2 := by
  let S := shiftedGridIndices N a b σ
  have he : (∑ j : Fin N, (g ((j.val : ℝ)+σ))^2) =
      ∑ j ∈ S, (g ((j.val : ℝ)+σ))^2 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro j hj hjS
    have hz : g ((j.val : ℝ)+σ)=0 := by
      by_contra hh
      have hb := hband _ hh
      apply hjS
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
    rw [hz]
    norm_num
  rw [he]
  calc
    _ ≤ ∑ j ∈ S, M^2 := by
      apply Finset.sum_le_sum
      intro j hj
      have h := hbound ((j.val : ℝ)+σ)
      nlinarith [sq_abs (g ((j.val : ℝ)+σ)),abs_nonneg (g ((j.val : ℝ)+σ))]
    _ = (S.card : ℝ)*M^2 := by simp
    _ ≤ (b-a+1)*M^2 :=
      mul_le_mul_of_nonneg_right (shiftedGridIndices_card_le hab) (sq_nonneg M)

#print axioms shifted_grid_square_sum_le
end
end AiMath.Quantum.Hamming
