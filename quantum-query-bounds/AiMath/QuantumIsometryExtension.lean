module

public import AiMath.QuantumCanonicalPOVM
public import AiMath.QuantumQueryPOVM

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators ComplexOrder MatrixOrder
open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

 theorem isometry_normSq_sum (J : Matrix ι κ ℂ) (hJ : Jᴴ*J=1) (v : κ → ℂ) :
    (∑ i,Complex.normSq ((J *ᵥ v) i))=∑ S,Complex.normSq (v S) := by
  have hh : star (J *ᵥ v) ⬝ᵥ (J *ᵥ v)=star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,hJ,Matrix.one_mulVec]
  apply Complex.ofReal_injective
  simpa [dotProduct,Complex.normSq_eq_conj_mul_self] using hh

 theorem isometry_complement_posSemidef (J : Matrix ι κ ℂ) (hJ : Jᴴ*J=1) :
    (1-J*Jᴴ).PosSemidef := by
  have hi : (J*Jᴴ)*(J*Jᴴ)=J*Jᴴ := by
    calc
      _ = J*(Jᴴ*J)*Jᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hJ,Matrix.mul_one]
  have he : (1-J*Jᴴ)ᴴ*(1-J*Jᴴ)=1-J*Jᴴ := by
    simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hi]
    abel
  rw [← he]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Extend an effect by zero on the orthogonal complement of an isometric code. -/
 theorem isometry_effect_binary (J : Matrix ι κ ℂ) (hJ : Jᴴ*J=1)
    (E : Matrix κ κ ℂ) (hE : E.PosSemidef) (hEc : (1-E).PosSemidef) :
    (J*E*Jᴴ).PosSemidef ∧ (1-J*E*Jᴴ).PosSemidef := by
  refine ⟨?_,?_⟩
  · simpa only [Matrix.conjTranspose_conjTranspose] using hE.conjTranspose_mul_mul_same Jᴴ
  · have hc := (isometry_complement_posSemidef J hJ).add
      (hEc.conjTranspose_mul_mul_same Jᴴ)
    have he : (1-J*Jᴴ)+J*(1-E)*Jᴴ=1-J*E*Jᴴ := by
      simp only [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]
      abel
    simpa only [Matrix.conjTranspose_conjTranspose,he] using hc

 theorem isometry_effect_Born (J : Matrix ι κ ℂ) (hJ : Jᴴ*J=1)
    (E : Matrix κ κ ℂ) (v : κ → ℂ) :
    star (J *ᵥ v) ⬝ᵥ ((J*E*Jᴴ) *ᵥ (J *ᵥ v))=star v ⬝ᵥ (E *ᵥ v) := by
  rw [compressed_effect_quadratic]
  have he : Jᴴ*(J*E*Jᴴ)*J=E := by
    calc
      _ = (Jᴴ*J)*E*(Jᴴ*J) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hJ,Matrix.one_mul,Matrix.mul_one]
  rw [he]

#print axioms isometry_effect_binary
#print axioms isometry_effect_Born
end AiMath.Quantum
