module

public import AiMath.QuantumParallelFourierBias
public import AiMath.QuantumQueryProjectionState

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

noncomputable def cutoffWalshEmbedding (n q : ℕ) :
    Matrix (Cube n) (RetainedFourier n q) ℝ :=
  fun x S => (Real.sqrt ((2:ℝ)^n))⁻¹*walsh S.val x

 theorem cutoffWalshEmbedding_isometry (n q : ℕ) :
    (cutoffWalshEmbedding n q).transpose*cutoffWalshEmbedding n q=1 := by
  have hN : 0 < (2:ℝ)^n := by positivity
  have hs : ((Real.sqrt ((2:ℝ)^n))⁻¹)^2=((2:ℝ)^n)⁻¹ := by
    rw [inv_pow,Real.sq_sqrt hN.le]
  ext S T
  have he : ((cutoffWalshEmbedding n q).transpose*cutoffWalshEmbedding n q) S T=
      ((Real.sqrt ((2:ℝ)^n))⁻¹)^2 * ∑ x : Cube n,walsh S.val x*walsh T.val x := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,cutoffWalshEmbedding,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [he,hs,walsh_orthogonality]
  by_cases h : S=T
  · subst T; simp [hN.ne']
  · have hh : S.val ≠ T.val := fun hv => h (Subtype.ext hv)
    simp [h,hh]

 theorem cutoffWalshEmbedding_uniform_state (n q : ℕ) (x y : Cube n) :
    (cutoffWalshEmbedding n q *ᵥ canonicalParallelState q
      (fun _ => retainedUniformWeight n q) x) y=realInterrogationOutput n q x y := by
  have hc : retainedUniformWeight n q=(Real.sqrt ((cutoff n q).card : ℝ))⁻¹ := by
    simp [retainedUniformWeight,RetainedFourier]
  have hleft : (cutoffWalshEmbedding n q *ᵥ canonicalParallelState q
      (fun _ => retainedUniformWeight n q) x) y=
      (Real.sqrt ((2:ℝ)^n))⁻¹ * ∑ S ∈ cutoff n q,
        walsh S y*(walsh S x*(Real.sqrt ((cutoff n q).card : ℝ))⁻¹) := by
    simp only [Matrix.mulVec,dotProduct,cutoffWalshEmbedding,canonicalParallelState,hc]
    have he := Finset.sum_coe_sort (cutoff n q) (fun S =>
      (Real.sqrt ((2:ℝ)^n))⁻¹*walsh S y*
        ((Real.sqrt ((cutoff n q).card : ℝ))⁻¹*walsh S x))
    rw [he,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    ring
  rw [hleft]
  unfold realInterrogationOutput
  simp only [uniformSubsetCoefficient,mul_ite,mul_zero]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]

/-- The canonical uniform phase state is exactly the normalized input-space
projection column under a genuine isometry. -/
theorem cutoffWalshEmbedding_projection (n q : ℕ) (x : Cube n) :
    cutoffWalshEmbedding n q *ᵥ canonicalParallelState q
      (fun _ => retainedUniformWeight n q) x =
      (fun y => cutoffKernel n q y x/
        Real.sqrt ((cutoff n q).card/(2:ℝ)^n)) := by
  ext y
  rw [cutoffWalshEmbedding_uniform_state,realInterrogationOutput_projection_normalized]

#print axioms cutoffWalshEmbedding_isometry
#print axioms cutoffWalshEmbedding_projection
end AiMath.Quantum
