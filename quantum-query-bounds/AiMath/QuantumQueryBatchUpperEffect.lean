module

public import AiMath.QuantumCanonicalEmbedding

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators MatrixOrder
open Matrix

/-- Compress an arbitrary real binary effect on computational input space
through the proved retained Walsh isometry. -/
theorem cutoffWalsh_compressed_effect (n q : ℕ) (E : Matrix (Cube n) (Cube n) ℝ)
    (hE : E.PosSemidef) (hEc : (1-E).PosSemidef) :
    let T := cutoffWalshEmbedding n q
    (T.transpose*E*T).PosSemidef ∧ (1-T.transpose*E*T).PosSemidef := by
  let T := cutoffWalshEmbedding n q
  have ht : T.conjTranspose=T.transpose := by simp
  refine ⟨?_,?_⟩
  · simpa only [ht] using hE.conjTranspose_mul_mul_same T
  · have hh := hEc.conjTranspose_mul_mul_same T
    have he : T.transpose*(1-E)*T=1-T.transpose*E*T := by
      rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,cutoffWalshEmbedding_isometry]
    simpa only [ht,he] using hh

 theorem cutoffWalsh_Born (n q : ℕ) (E : Matrix (Cube n) (Cube n) ℝ)
    (v : RetainedFourier n q → ℝ) :
    (cutoffWalshEmbedding n q *ᵥ v) ⬝ᵥ (E *ᵥ (cutoffWalshEmbedding n q *ᵥ v)) =
      v ⬝ᵥ (((cutoffWalshEmbedding n q).transpose*E*cutoffWalshEmbedding n q) *ᵥ v) := by
  have hh := Matrix.dotProduct_transpose_mulVec (cutoffWalshEmbedding n q) v
    (E *ᵥ (cutoffWalshEmbedding n q *ᵥ v))
  calc
    _ = (E *ᵥ (cutoffWalshEmbedding n q *ᵥ v)) ⬝ᵥ (cutoffWalshEmbedding n q *ᵥ v) := dotProduct_comm _ _
    _ = v ⬝ᵥ ((cutoffWalshEmbedding n q).transpose *ᵥ (E *ᵥ (cutoffWalshEmbedding n q *ᵥ v))) := hh.symm
    _ = _ := by simp only [Matrix.mulVec_mulVec,← Matrix.mul_assoc]

#print axioms cutoffWalsh_compressed_effect
end AiMath.Quantum
