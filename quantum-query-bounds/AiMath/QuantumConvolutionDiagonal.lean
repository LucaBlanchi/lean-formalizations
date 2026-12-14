module

public import AiMath.QuantumConvolutionAutocorrelation

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators symmDiff
open Matrix

 def symmDiffEquiv {n : ℕ} (S : Finset (Fin n)) :
    Finset (Fin n) ≃ Finset (Fin n) where
  toFun T := S ∆ T
  invFun T := S ∆ T
  left_inv T := symmDiff_symmDiff_cancel_left S T
  right_inv T := symmDiff_symmDiff_cancel_left S T

/-- The actual entrywise square of the Fourier multiplication matrix. -/
noncomputable def fourierSquareKernel {n : ℕ} (F : Cube n → ℝ) :
    Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  fun S T => (signFourierMatrix F S T)^2

/-- Every Walsh character is a genuine eigenvector, with autocorrelation
as its eigenvalue. No spectral-gap bound is assumed. -/
theorem fourierSquareKernel_character {n : ℕ} (F : Cube n → ℝ) (z : Cube n)
    (S : Finset (Fin n)) :
    (fourierSquareKernel F *ᵥ (fun T => walsh T z)) S =
      realAutocorrelation F z*walsh S z := by
  have hreindex : (∑ T : Finset (Fin n),(fourier F (S ∆ T))^2*walsh T z)=
      ∑ R : Finset (Fin n),(fourier F R)^2*walsh (S ∆ R) z := by
    simpa [symmDiffEquiv] using
      Equiv.sum_comp (symmDiffEquiv S)
        (fun R : Finset (Fin n) => (fourier F R)^2*walsh (S ∆ R) z)
  change (∑ T : Finset (Fin n),(signFourierMatrix F S T)^2*walsh T z)=_
  simp_rw [signFourierMatrix_entry]
  rw [hreindex]
  calc
    (∑ R : Finset (Fin n),(fourier F R)^2*walsh (S ∆ R) z)=
        walsh S z*(∑ R : Finset (Fin n),(fourier F R)^2*walsh R z) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro R _
      rw [walsh_mul]
      ring
    _ = _ := by rw [← realAutocorrelation_fourier]; ring

 theorem fourierSquareKernel_walsh (n : ℕ) (F : Cube n → ℝ) :
    fourierSquareKernel F*walshMatrix n = walshMatrix n*
      Matrix.diagonal (fun T => realAutocorrelation F ((cubeSubsetEquiv n).symm T)) := by
  ext S T
  have hleft : (fourierSquareKernel F*walshMatrix n) S T =
      (Real.sqrt ((2:ℝ)^n))⁻¹*
        (fourierSquareKernel F *ᵥ (fun A => walsh A ((cubeSubsetEquiv n).symm T))) S := by
    change (∑ A, fourierSquareKernel F S A*walshMatrix n A T)=_
    simp only [Matrix.mulVec,dotProduct]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro A _
    rw [walshMatrix,walsh_pairing_symmetric T A]
    ring
  rw [hleft,fourierSquareKernel_character,Matrix.mul_diagonal]
  simp only [walshMatrix]
  rw [walsh_pairing_symmetric T S]
  ring

/-- Full orthogonal diagonalization, with the actual autocorrelations on the diagonal. -/
theorem fourierSquareKernel_diagonalization (n : ℕ) (F : Cube n → ℝ) :
    fourierSquareKernel F=walshMatrix n*
      Matrix.diagonal (fun T => realAutocorrelation F ((cubeSubsetEquiv n).symm T))*
      (walshMatrix n).transpose := by
  calc
    fourierSquareKernel F=fourierSquareKernel F*(walshMatrix n*(walshMatrix n).transpose) := by
      rw [walshMatrix_orthogonal_rows,mul_one]
    _ = (fourierSquareKernel F*walshMatrix n)*(walshMatrix n).transpose := by
      rw [Matrix.mul_assoc]
    _ = _ := by rw [fourierSquareKernel_walsh]

#print axioms fourierSquareKernel_character
#print axioms fourierSquareKernel_diagonalization
end AiMath.Quantum
