module

public import AiMath.QuantumQueryWalshTransform
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators symmDiff
open Matrix

 theorem walsh_pairing_symmetric {n : ℕ} (S T : Finset (Fin n)) :
    walsh S ((cubeSubsetEquiv n).symm T)=walsh T ((cubeSubsetEquiv n).symm S) := by
  simp only [walsh]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
    simp [cubeSubsetEquiv,bitSign,hs,ht]

 theorem walshMatrix_symmetric (n : ℕ) : (walshMatrix n).transpose=walshMatrix n := by
  ext S T
  exact congrArg (((Real.sqrt ((2:ℝ)^n))⁻¹) * ·) (walsh_pairing_symmetric S T)

 theorem walshMatrix_orthogonal_rows (n : ℕ) :
    walshMatrix n*(walshMatrix n).transpose=1 :=
  mul_eq_one_comm.mp (walshMatrix_orthogonal n)

/-- Multiplication by a real truth table in the actual orthonormal Fourier basis. -/
noncomputable def signFourierMatrix {n : ℕ} (F : Cube n → ℝ) :
    Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  (walshMatrix n).transpose *
    (Matrix.diagonal (fun S => F ((cubeSubsetEquiv n).symm S))*walshMatrix n)

 theorem signFourierMatrix_symmetric {n : ℕ} (F : Cube n → ℝ) :
    (signFourierMatrix F).transpose=signFourierMatrix F := by
  simp [signFourierMatrix,Matrix.transpose_mul,Matrix.mul_assoc]

 theorem signFourierMatrix_involution {n : ℕ} (F : Cube n → ℝ)
    (hF : ∀ x, F x*F x=1) : signFourierMatrix F*signFourierMatrix F=1 := by
  let H := walshMatrix n
  let D := Matrix.diagonal (fun S => F ((cubeSubsetEquiv n).symm S))
  have hD : D*D=1 := by
    dsimp [D]
    rw [Matrix.diagonal_mul_diagonal]
    ext S T
    by_cases h : S=T
    · subst T; simp [hF]
    · simp [Matrix.diagonal,h]
  change (H.transpose*(D*H))*(H.transpose*(D*H))=1
  calc
    (H.transpose*(D*H))*(H.transpose*(D*H)) =
        H.transpose*(D*(H*H.transpose)*D)*H := by noncomm_ring
    _ = H.transpose*H := by rw [walshMatrix_orthogonal_rows,mul_one,hD,mul_one]
    _ = 1 := walshMatrix_orthogonal n

 theorem signFourierMatrix_entry {n : ℕ} (F : Cube n → ℝ)
    (S T : Finset (Fin n)) : signFourierMatrix F S T=fourier F (S ∆ T) := by
  have hN : 0 ≤ (2:ℝ)^n := by positivity
  have hscale : ((Real.sqrt ((2:ℝ)^n))⁻¹)^2=((2:ℝ)^n)⁻¹ := by
    rw [inv_pow,Real.sq_sqrt hN]
  have he : (∑ A : Finset (Fin n), F ((cubeSubsetEquiv n).symm A)*
      walsh S ((cubeSubsetEquiv n).symm A)*walsh T ((cubeSubsetEquiv n).symm A))=
      ∑ x : Cube n, F x*walsh S x*walsh T x :=
    Equiv.sum_comp (cubeSubsetEquiv n).symm
      (fun x : Cube n => F x*walsh S x*walsh T x)
  calc
    signFourierMatrix F S T = ((Real.sqrt ((2:ℝ)^n))⁻¹)^2 *
        ∑ A : Finset (Fin n), F ((cubeSubsetEquiv n).symm A)*
          walsh S ((cubeSubsetEquiv n).symm A)*walsh T ((cubeSubsetEquiv n).symm A) := by
      change (∑ A, (walshMatrix n) A S *
        ((Matrix.diagonal (fun B => F ((cubeSubsetEquiv n).symm B)) * walshMatrix n) A T)) = _
      simp only [Matrix.diagonal_mul,walshMatrix,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A _
      ring
    _ = fourier F (S ∆ T) := by
      rw [hscale,he]
      simp only [fourier,_root_.zpow_neg,zpow_natCast,walsh_mul]
      apply congrArg (((2:ℝ)^n)⁻¹ * ·)
      apply Finset.sum_congr rfl
      intro x _
      ring

#print axioms signFourierMatrix_involution
#print axioms signFourierMatrix_entry
end AiMath.Quantum
