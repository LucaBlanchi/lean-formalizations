module

public import AiMath.LittlewoodReciprocalAlgebra
public import AiMath.LittlewoodSignPolynomialFacts

@[expose] public section

namespace AiMath.Littlewood
open Polynomial

/-- Reversing one factor preserves the exact integer reciprocal product,
including the normalization signs. -/
theorem integer_factor_companion_identity (A B : ℤ[X]) (hB0 : B.coeff 0*B.coeff 0=1) :
    (A*normalizedReciprocal B)*(A*normalizedReciprocal B).reverse=(A*B)*(A*B).reverse := by
  have hz : B.coeff 0≠0 := by intro h; rw [h,zero_mul] at hB0; exact zero_ne_one hB0
  have hC : (C (B.coeff 0):ℤ[X])*C (B.coeff 0)=1 := by rw [← C_mul,hB0,C_1]
  simp only [normalizedReciprocal,reverse_mul_of_domain,reverse_C]
  rw [reverse_invol_of_constant_ne_zero B hz]
  calc
    _ = (C (B.coeff 0)*C (B.coeff 0))*((A*B)*(A.reverse*B.reverse)) := by ring
    _ = _ := by rw [hC]; ring

/-- Two nonreciprocal monic factors give an actual competitor in the
unrestricted integer event of Theorem 1.3. -/
theorem hasIntegralCompetitor_of_nonreciprocal_factors {N : ℕ} {P A B : ℤ[X]}
    (hA : A.Monic) (hB : B.Monic) (hdeg : P.natDegree=N)
    (hP0 : P.coeff 0=1 ∨ P.coeff 0= -1) (hAB : A*B=P)
    (hAnot : A≠normalizedReciprocal A) (hBnot : B≠normalizedReciprocal B) :
    HasIntegralCompetitor N P := by
  obtain ⟨_ha0,hb0⟩ := factor_constant_signs P A B hP0 hAB
  have hBsq : B.coeff 0*B.coeff 0=1 := by rcases hb0 with hb | hb <;> rw [hb] <;> norm_num
  have hR := normalizedReciprocal_monic B hBsq
  refine ⟨A*normalizedReciprocal B,hA.mul hR,?_,?_,?_,?_⟩
  · rw [hA.natDegree_mul hR,normalizedReciprocal_degree B hBsq,← hA.natDegree_mul hB,hAB,hdeg]
  · rw [integer_factor_companion_identity A B hBsq,hAB]
  · intro he
    rw [← hAB] at he
    exact hBnot (mul_left_cancel₀ hA.ne_zero he).symm
  · intro he
    rw [← hAB,normalizedReciprocal_mul] at he
    exact hAnot (mul_right_cancel₀ hR.ne_zero he)

#print axioms hasIntegralCompetitor_of_nonreciprocal_factors
end AiMath.Littlewood
