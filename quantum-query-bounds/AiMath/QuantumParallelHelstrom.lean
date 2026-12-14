module

public import AiMath.QuantumHelstrom
public import AiMath.QuantumParallelFourierBias

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators MatrixOrder
open Matrix

/-- Exact optimum for a fixed canonical initial state, including singular
sandwiches and zero weights. The optimal binary effect is constructed. -/
theorem canonical_fixed_weight_optimum {n : ℕ} (F : Cube n → ℝ) (q : ℕ)
    (u : RetainedFourier n q → ℝ) (hu : ∑ S,(u S)^2=1) :
    ∃ G : Matrix (RetainedFourier n q) (RetainedFourier n q) ℝ,
      G.PosSemidef ∧ (1-G).PosSemidef ∧
      canonicalAverageError F q G u=
        (1-Matrix.trace (CFC.abs (Matrix.diagonal u*retainedFourierMatrix F q*Matrix.diagonal u)))/2 ∧
      ∀E,E.PosSemidef → (1-E).PosSemidef →
        (1-Matrix.trace (CFC.abs (Matrix.diagonal u*retainedFourierMatrix F q*Matrix.diagonal u)))/2≤
          canonicalAverageError F q E u := by
  let A := Matrix.diagonal u*retainedFourierMatrix F q*Matrix.diagonal u
  have hA : A.IsHermitian := by
    have h := Matrix.isHermitian_conjTranspose_mul_mul (Matrix.diagonal u)
      (retainedFourierMatrix_isHermitian F q)
    simpa [A] using h
  obtain ⟨G,hG,hGc,hopt⟩ := hermitian_optimal_binary_bias A hA
  refine ⟨G,hG,hGc,?_,?_⟩
  · rw [canonicalAverageError_eq_bias F q G u hu,hopt]
  · intro E hE hEc
    rw [canonicalAverageError_eq_bias F q E u hu]
    have hb := binary_bias_le_absolute_trace A E hA hE hEc
    linarith

#print axioms canonical_fixed_weight_optimum
end AiMath.Quantum
