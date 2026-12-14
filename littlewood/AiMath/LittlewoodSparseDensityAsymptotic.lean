module

public import AiMath.LittlewoodSparseDensityRate
public import AiMath.LittlewoodExactSparseCount

@[expose] public section

namespace AiMath.Littlewood
open Filter
open scoped BigOperators Classical Topology

/-- An explicit absolute constant for the O(sigma log(1/sigma)) rate. -/
theorem sparseBinomialSum_small_density (N : ℕ) {σ : ℝ} (hσ : 0<σ) (hsmall : σ≤1/4) :
    sparseBinomialSum N (Nat.floor (σ*(N:ℝ)))≤
      Real.exp (3*σ+(6*σ*Real.log (1/σ))*(N:ℝ)) := by
  have hl2 : (1/2:ℝ)≤Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at hh ⊢
    exact hh
  have hlu2 : Real.log 2≤1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at hh ⊢
    exact hh
  have hlogσ : Real.log σ≤-1 := by
    have hh := Real.log_le_log hσ hsmall
    have he : Real.log (1/4:ℝ)=-2*Real.log 2 := by
      rw [show (1/4:ℝ)=(2^2)⁻¹ by norm_num,Real.log_inv,Real.log_pow]
      ring
    rw [he] at hh
    linarith
  have hloginv : Real.log (1/σ)=-Real.log σ := by rw [one_div,Real.log_inv]
  have hcoef : σ*(3+Real.log 2-(3/2:ℝ)*Real.log σ)≤6*σ*Real.log (1/σ) := by
    rw [hloginv]
    have hh : 3+Real.log 2-(3/2:ℝ)*Real.log σ≤-6*Real.log σ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hh hσ.le]
  apply (sparseBinomialSum_density_bound N hσ (by linarith)).trans
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hcoef (show (0:ℝ)≤N by positivity)]

/-- Positive-support sum in the paper, bounded by the same sum with k=0. -/
theorem nonzero_sparse_count_le_binomialSum (N S : ℕ) :
    (Nat.card (NonzeroNormSparsePolynomial N S):ℝ)≤sparseBinomialSum N S := by
  have hc := nonzero_norm_sparse_polynomial_count N S
  have hcR : (Nat.card (NonzeroNormSparsePolynomial N S):ℝ)≤
      ∑ k : Fin S,((N+1).choose (k.val+1):ℝ)*2^(k.val+1)*
        ((Nat.floor (2*Real.sqrt ((N+1:ℝ)*(k.val+1)))).choose (k.val+1):ℝ) := by
    exact_mod_cast hc
  apply hcR.trans
  let f : ℕ → ℝ := fun k => ((N+1).choose k:ℝ)*2^k*
    ((Nat.floor (2*Real.sqrt ((N+1:ℝ)*k))).choose k:ℝ)
  have hsum : (∑ k : Fin S,f (k.val+1))≤sparseBinomialSum N S := by
    rw [Fin.sum_univ_eq_sum_range (fun k => f (k+1)) S]
    change (∑ k∈Finset.range S,f (k+1))≤∑ k∈Finset.range (S+1),f k
    rw [Finset.sum_range_succ']
    have hf0 : 0≤f 0 := by dsimp [f]; positivity
    linarith
  simpa only [f,Nat.cast_add,Nat.cast_one] using hsum

theorem nonzero_sparse_count_small_density (N : ℕ) {σ : ℝ} (hσ : 0<σ) (hsmall : σ≤1/4) :
    (Nat.card (NonzeroNormSparsePolynomial N (Nat.floor (σ*(N:ℝ)))):ℝ)≤
      Real.exp (3*σ+(6*σ*Real.log (1/σ))*(N:ℝ)) :=
  (nonzero_sparse_count_le_binomialSum N _).trans (sparseBinomialSum_small_density N hσ hsmall)

/-- The literal asymptotic form: an absolute rate constant and an explicitly
proved o(1) correction. -/
theorem sparse_binomial_density_rate {σ : ℝ} (hσ : 0<σ) (hsmall : σ≤1/4) :
    ∃ r : ℕ → ℝ,Tendsto r atTop (𝓝 0) ∧ ∀ N : ℕ,1≤N →
      sparseBinomialSum N (Nat.floor (σ*(N:ℝ)))≤
        Real.exp ((N:ℝ)*(6*σ*Real.log (1/σ)+r N)) := by
  refine ⟨fun N => 3*σ/(N:ℝ),?_,?_⟩
  · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  · intro N hN
    have hNR : (1:ℝ)≤N := by exact_mod_cast hN
    have hn0 : (N:ℝ)≠0 := by linarith
    have he : (N:ℝ)*(6*σ*Real.log (1/σ)+3*σ/(N:ℝ))=
        3*σ+(6*σ*Real.log (1/σ))*(N:ℝ) := by field_simp <;> ring
    rw [he]
    exact sparseBinomialSum_small_density N hσ hsmall

#print axioms sparse_binomial_density_rate
#print axioms nonzero_sparse_count_small_density
end AiMath.Littlewood
