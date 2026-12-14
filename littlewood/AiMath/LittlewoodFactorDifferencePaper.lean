module

public import AiMath.LittlewoodFactorDifference
public import AiMath.LittlewoodTargets

@[expose] public section

namespace AiMath.Littlewood
open Polynomial

/-- The ambient-degree construction is literally Q-P† with the normalized
reciprocal and companion Q=A B† used in the manuscript. -/
theorem factorDifference_eq_companion_difference (A B : ℤ[X]) (d e : ℕ)
    (hA : A.Monic) (hB : B.Monic) (hd : A.natDegree=d) (he : B.natDegree=e) :
    factorDifference A B d e=A*normalizedReciprocal B-normalizedReciprocal (A*B) := by
  have hAB : (A*B).natDegree=d+e := by rw [hA.natDegree_mul hB,hd,he]
  have hBr : reflect e B=B.reverse := by rw [← he]; rfl
  have hPr : reflect (d+e) (A*B)=(A*B).reverse := by rw [← hAB]; rfl
  rw [factorDifference_expansion,← reflect_mul _ _ hd.le he.le,hPr,hBr]
  simp only [normalizedReciprocal,mul_coeff_zero]

#print axioms factorDifference_eq_companion_difference
end AiMath.Littlewood
