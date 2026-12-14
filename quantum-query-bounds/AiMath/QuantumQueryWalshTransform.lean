module

public import AiMath.QuantumQueryInterrogation
public import AiMath.QuantumCubeProjection
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

/-- The basis labels of the Fourier space and the computational input space
are identified by the set of true coordinates. -/
def cubeSubsetEquiv (n : ℕ) : Cube n ≃ Finset (Fin n) where
  toFun x := Finset.univ.filter (fun i => x i = true)
  invFun S i := decide (i ∈ S)
  left_inv x := by
    funext i
    cases hx : x i <;> simp [hx]
  right_inv S := by
    ext i
    simp

/-- Normalized Walsh change of basis, as a square real matrix. -/
noncomputable def walshMatrix (n : ℕ) :
    Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  fun S T => (Real.sqrt ((2:ℝ)^n))⁻¹ * walsh T ((cubeSubsetEquiv n).symm S)

 theorem walshMatrix_orthogonal (n : ℕ) : (walshMatrix n).transpose * walshMatrix n = 1 := by
  ext S T
  have hN : (0:ℝ)<(2:ℝ)^n := by positivity
  have hs : (Real.sqrt ((2:ℝ)^n))^2 = (2:ℝ)^n := Real.sq_sqrt hN.le
  have hs0 : Real.sqrt ((2:ℝ)^n) ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
  have he : (∑ A : Finset (Fin n),
      walsh S ((cubeSubsetEquiv n).symm A) * walsh T ((cubeSubsetEquiv n).symm A)) =
      ∑ x : Cube n,walsh S x*walsh T x :=
    Equiv.sum_comp (cubeSubsetEquiv n).symm (fun x => walsh S x*walsh T x)
  have hfactor : ((walshMatrix n).transpose * walshMatrix n) S T =
      ((Real.sqrt ((2:ℝ)^n))⁻¹)^2 *
        ∑ A : Finset (Fin n),
          walsh S ((cubeSubsetEquiv n).symm A) * walsh T ((cubeSubsetEquiv n).symm A) := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,walshMatrix,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro A hA
    ring
  rw [hfactor,he,walsh_orthogonality]
  by_cases h : S=T
  · subst T
    simp only [ite_true,Matrix.one_apply_eq]
    field_simp
    exact hs.symm
  · simp [h]

#print axioms walshMatrix_orthogonal
end AiMath.Quantum
