module

public import AiMath.QuantumConvolutionDiagonal
public import AiMath.QuantumMatrixProjection

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

/-- Convolution with a prescribed character multiplier. -/
noncomputable def addressedSpectralKernel {n : ℕ} (a : Cube n → ℝ) :
    Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  walshMatrix n * diagonal (fun T => a ((cubeSubsetEquiv n).symm T)) *
    (walshMatrix n).transpose

/-- Uniform error in the character multipliers controls the complete
counting L2 norm, including indicators of rare missing sets. -/
theorem addressed_spectral_discrepancy {n : ℕ} (F : Cube n → ℝ) (a : Cube n → ℝ)
    (ε : ℝ) (_hε : 0 ≤ ε) (h : ∀ z, |realAutocorrelation F z-a z| ≤ ε)
    (v : Finset (Fin n) → ℝ) :
    (∑ S, (((fourierSquareKernel F-addressedSpectralKernel a) *ᵥ v) S)^2) ≤
      ε^2 * ∑ S, (v S)^2 := by
  let H := walshMatrix n
  let w := H.transpose *ᵥ v
  let d := fun T => realAutocorrelation F ((cubeSubsetEquiv n).symm T)-
    a ((cubeSubsetEquiv n).symm T)
  have he : fourierSquareKernel F-addressedSpectralKernel a = H * diagonal d * H.transpose := by
    rw [fourierSquareKernel_diagonalization]
    have hdia : diagonal d = diagonal (fun T => realAutocorrelation F ((cubeSubsetEquiv n).symm T)) -
        diagonal (fun T => a ((cubeSubsetEquiv n).symm T)) := by
      ext i j
      by_cases hij : i=j <;> simp [d,hij]
    rw [hdia,Matrix.mul_sub,Matrix.sub_mul]
    rfl
  rw [he,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    orthogonal_square_sum H (walshMatrix_orthogonal n)]
  have hn : ∑ S, (w S)^2 = ∑ S, (v S)^2 :=
    orthogonal_square_sum H.transpose (by simpa [H] using walshMatrix_orthogonal_rows n) v
  rw [← hn,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  simp only [Matrix.mulVec_diagonal]
  change (d S*w S)^2 ≤ ε^2*(w S)^2
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hh := h ((cubeSubsetEquiv n).symm S)
  have ha := abs_le.mp hh
  change (d S)^2 ≤ ε^2
  have hd : -ε ≤ d S ∧ d S ≤ ε := ha
  nlinarith [mul_nonneg (sub_nonneg.mpr hd.2) (by linarith : 0 ≤ ε+d S)]

#print axioms addressed_spectral_discrepancy
end AiMath.Quantum
