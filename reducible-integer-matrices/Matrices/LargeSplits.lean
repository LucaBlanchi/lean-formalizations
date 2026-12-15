module

public import Matrices.PatternUpper
public import Matrices.Exponent

@[expose] public section


namespace Matrices

open Filter Finset Real

/-- §4. If the smaller degree exceeds two, summing over the finitely many
degrees preserves a full power saving relative to the quadratic count. -/
theorem PatternUpper.largeSplits {n : ℕ} {b : Body} (h : PatternUpper n b) (hn : 4 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      (↑(∑ k ∈ Icc 3 (n/2), splitDegreeCount n k (n-k) b T) : ℝ) ≤
        C * T^(n^2+3-2*n) * log T := by
  obtain ⟨C,hC,hbound⟩ := h.uniform
  refine ⟨((Icc 3 (n/2)).card : ℝ) * C, by positivity, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (1 : ℝ)] with T hb hT
  have hlog := log_nonneg hT
  rw [Nat.cast_sum, mul_assoc, mul_assoc, ← mul_assoc C, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro k hk
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  have hk' : k ∈ Icc 2 (n-2) := mem_Icc.mpr ⟨by omega, by omega⟩
  refine (hb k hk').trans ?_
  have hprod := split_product_gt (k := k) (l := n-k) (n := n) hl (by omega) (by omega)
  have he : n^2-k*(n-k) ≤ n^2+3-2*n := by omega
  gcongr

end Matrices
