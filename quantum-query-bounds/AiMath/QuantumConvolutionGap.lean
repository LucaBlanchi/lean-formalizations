module

public import AiMath.QuantumConvolutionDiagonal
public import AiMath.QuantumMatrixProjection

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

 theorem realAutocorrelation_zero {n : ℕ} (F : Cube n → ℝ)
    (hF : ∀ x, F x*F x=1) : realAutocorrelation F (fun _ => false)=1 := by
  have ht (x : Cube n) : cubeTranslate (fun _ => false) x=x := by
    funext i
    simp [cubeTranslate]
  simp only [realAutocorrelation,ht,hF,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one]
  simp [Cube]

/-- The concrete Fourier matrix gap used to control both the missing block
and the weights of every low-error parallel algorithm. -/
theorem fourier_square_global_gap {n : ℕ} (F : Cube n → ℝ) (ρ : ℝ)
    (hF : ∀ x, F x*F x=1)
    (hρ : ∀ z : Cube n, z ≠ (fun _ => false) → realAutocorrelation F z ≤ ρ)
    (v : Finset (Fin n) → ℝ) :
    (∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
      v S*(signFourierMatrix F S T)^2*v T) ≤
      ρ*(∑ S : Finset (Fin n),(v S)^2) +
      (1-ρ)*(∑ S : Finset (Fin n),v S)^2/(2:ℝ)^n := by
  let H := walshMatrix n
  let w := H.transpose *ᵥ v
  let a := fun T => realAutocorrelation F ((cubeSubsetEquiv n).symm T)
  have hnorm : (∑ T,(w T)^2)=∑ T,(v T)^2 :=
    orthogonal_square_sum H.transpose (by
      simpa only [Matrix.transpose_transpose] using walshMatrix_orthogonal_rows n) v
  have hN : 0 < (2:ℝ)^n := by positivity
  have hw : w ∅=(Real.sqrt ((2:ℝ)^n))⁻¹*(∑ S : Finset (Fin n),v S) := by
    change (∑ S,(walshMatrix n) S ∅*v S)=_
    simp only [walshMatrix,walsh_empty,mul_one,Finset.mul_sum]
  have hwsq : (w ∅)^2=((2:ℝ)^n)⁻¹*(∑ S : Finset (Fin n),v S)^2 := by
    rw [hw,mul_pow,inv_pow,Real.sq_sqrt hN.le]
  have hzero : (cubeSubsetEquiv n).symm ∅=(fun _ => false) := by
    funext i
    simp [cubeSubsetEquiv]
  have ha0 : a ∅=1 := by dsimp [a]; rw [hzero,realAutocorrelation_zero F hF]
  have ha (T : Finset (Fin n)) (hT : T ≠ ∅) : a T ≤ ρ := by
    apply hρ
    intro hz
    have he := congrArg (cubeSubsetEquiv n) hz
    have : T=∅ := by simpa [cubeSubsetEquiv] using he
    exact hT this
  have hform : v ⬝ᵥ (fourierSquareKernel F *ᵥ v)=∑ T,a T*(w T)^2 := by
    rw [fourierSquareKernel_diagonalization]
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose]
    simp only [Matrix.mulVec_diagonal,dotProduct]
    apply Finset.sum_congr rfl
    intro T _
    change w T*(a T*w T)=a T*(w T)^2
    ring
  have hpoint (T : Finset (Fin n)) :
      a T*(w T)^2 ≤ ρ*(w T)^2+(if T=∅ then (1-ρ)*(w T)^2 else 0) := by
    by_cases hT : T=∅
    · subst T; rw [ha0]; simp only [ite_true]; nlinarith
    · simp only [if_neg hT,add_zero]
      exact mul_le_mul_of_nonneg_right (ha T hT) (sq_nonneg _)
  have hsum : (∑ T,a T*(w T)^2) ≤ ρ*(∑ T,(w T)^2)+(1-ρ)*(w ∅)^2 := by
    have hh := Finset.sum_le_sum (fun T (_ : T ∈ Finset.univ) => hpoint T)
    simpa only [Finset.sum_add_distrib,← Finset.mul_sum,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true] using hh
  have hq : (∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
      v S*(signFourierMatrix F S T)^2*v T)=v ⬝ᵥ (fourierSquareKernel F *ᵥ v) := by
    simp only [dotProduct,Matrix.mulVec,fourierSquareKernel,Finset.mul_sum,mul_assoc]
  calc
    _ = ∑ T,a T*(w T)^2 := hq.trans hform
    _ ≤ ρ*(∑ T,(w T)^2)+(1-ρ)*(w ∅)^2 := hsum
    _ = _ := by rw [hnorm,hwsq]; ring

#print axioms fourier_square_global_gap
end AiMath.Quantum
