module

public import AiMath.QuantumIsometryExtension

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators MatrixOrder
open Matrix

 theorem real_isometry_square_sum {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (J : Matrix ι κ ℝ) (hJ : J.transpose*J=1) (v : κ → ℝ) :
    (∑ i,((J *ᵥ v) i)^2)=∑ S,(v S)^2 := by
  have hh := Matrix.dotProduct_transpose_mulVec J v (J *ᵥ v)
  rw [Matrix.mulVec_mulVec,hJ,Matrix.one_mulVec] at hh
  simpa only [dotProduct,pow_two] using hh.symm

 theorem real_isometry_effect_binary {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (J : Matrix ι κ ℝ) (hJ : J.transpose*J=1)
    (E : Matrix κ κ ℝ) (hE : E.PosSemidef) (hEc : (1-E).PosSemidef) :
    (J*E*J.transpose).PosSemidef ∧ (1-J*E*J.transpose).PosSemidef := by
  have hi : (J*J.transpose)*(J*J.transpose)=J*J.transpose := by
    calc
      _ = J*(J.transpose*J)*J.transpose := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hJ,Matrix.mul_one]
  have he : (1-J*J.transpose).conjTranspose*(1-J*J.transpose)=1-J*J.transpose := by
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_sub,
      Matrix.transpose_one,Matrix.transpose_mul,Matrix.transpose_transpose,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hi]
    abel
  have hR : (1-J*J.transpose).PosSemidef := by
    rw [← he]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  refine ⟨?_,?_⟩
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hE.mul_mul_conjTranspose_same J
  · have hc := hR.add (hEc.mul_mul_conjTranspose_same J)
    have heq : (1-J*J.transpose)+J*(1-E)*J.transpose=1-J*E*J.transpose := by
      simp only [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]
      abel
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,heq] using hc

 theorem real_isometry_effect_Born {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (J : Matrix ι κ ℝ) (hJ : J.transpose*J=1) (E : Matrix κ κ ℝ) (v : κ → ℝ) :
    (J *ᵥ v) ⬝ᵥ ((J*E*J.transpose) *ᵥ (J *ᵥ v))=v ⬝ᵥ (E *ᵥ v) := by
  have he : J.transpose*(J*E*J.transpose)*J=E := by
    calc
      _ = (J.transpose*J)*E*(J.transpose*J) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hJ,Matrix.one_mul,Matrix.mul_one]
  have hh := Matrix.dotProduct_transpose_mulVec J v ((J*E*J.transpose) *ᵥ (J *ᵥ v))
  have hc : (J *ᵥ v) ⬝ᵥ ((J*E*J.transpose) *ᵥ (J *ᵥ v))=
      v ⬝ᵥ ((J.transpose*(J*E*J.transpose)*J) *ᵥ v) := by
    calc
      _ = ((J*E*J.transpose) *ᵥ (J *ᵥ v)) ⬝ᵥ (J *ᵥ v) := dotProduct_comm _ _
      _ = v ⬝ᵥ (J.transpose *ᵥ ((J*E*J.transpose) *ᵥ (J *ᵥ v))) := hh.symm
      _ = _ := by simp only [Matrix.mulVec_mulVec,← Matrix.mul_assoc]
  rwa [he] at hc

#print axioms real_isometry_effect_binary
end AiMath.Quantum
