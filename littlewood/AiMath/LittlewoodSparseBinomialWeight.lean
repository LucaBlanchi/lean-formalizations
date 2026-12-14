module

public import AiMath.LittlewoodBinomialExpWeight

@[expose] public section

namespace AiMath.Littlewood
open scoped BigOperators Classical

noncomputable def sparseBinomialSum (N S : ℕ) : ℝ :=
  ∑ k∈Finset.range (S+1),( (N+1).choose k:ℝ)*2^k*
    ((Nat.floor (2*Real.sqrt ((N+1:ℝ)*k))).choose k:ℝ)

/-- Two generating variables keep the support and magnitude costs separate.
The zero-support term is included, making the final upper bound stronger. -/
theorem sparseBinomialSum_weighted (N S : ℕ) (hS : S≤N+1) (y t L : ℝ)
    (hy : 0<y) (ht : 0<t) (hz : y*t/2≤1)
    (hcap : ∀ k : ℕ,k≤S → (Nat.floor (2*Real.sqrt ((N+1:ℝ)*k)):ℝ)*t≤L) :
    sparseBinomialSum N S*(y*t/2)^S≤Real.exp L*(1+y)^(N+1) := by
  let z := y*t/2
  have hz0 : 0<z := by dsimp [z]; positivity
  calc
    _ = ∑ k∈Finset.range (S+1),((N+1).choose k:ℝ)*2^k*
        ((Nat.floor (2*Real.sqrt ((N+1:ℝ)*k))).choose k:ℝ)*z^S := by
      rw [sparseBinomialSum,Finset.sum_mul]
    _ ≤ ∑ k∈Finset.range (S+1),Real.exp L*((N+1).choose k:ℝ)*y^k := by
      apply Finset.sum_le_sum
      intro k hk
      have hkS : k≤S := by have := Finset.mem_range.mp hk; omega
      let M := Nat.floor (2*Real.sqrt ((N+1:ℝ)*k))
      have hb : (M.choose k:ℝ)*t^k≤Real.exp L :=
        (binomial_weight_le_exp M k t ht).trans (Real.exp_le_exp.mpr (hcap k hkS))
      calc
        _ ≤ ((N+1).choose k:ℝ)*2^k*(M.choose k:ℝ)*z^k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz0.le hz hkS) (by positivity)
        _ = ((N+1).choose k:ℝ)*y^k*((M.choose k:ℝ)*t^k) := by
          have he : (2:ℝ)^k*z^k=y^k*t^k := by
            rw [← mul_pow,← mul_pow]
            congr 1
            dsimp [z]
            ring
          calc
            _ = ((N+1).choose k:ℝ)*(M.choose k:ℝ)*(2^k*z^k) := by ring
            _ = _ := by rw [he]; ring
        _ ≤ ((N+1).choose k:ℝ)*y^k*Real.exp L :=
          mul_le_mul_of_nonneg_left hb (by positivity)
        _ = _ := by ring
    _ = Real.exp L*(∑ k∈Finset.range (S+1),((N+1).choose k:ℝ)*y^k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ ≤ Real.exp L*(∑ k∈Finset.range (N+2),((N+1).choose k:ℝ)*y^k) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos L).le
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (by intro k _ _; positivity)
    _ = _ := by rw [show N+2=N+1+1 by omega,binomial_generating_sum]

#print axioms sparseBinomialSum_weighted
end AiMath.Littlewood
