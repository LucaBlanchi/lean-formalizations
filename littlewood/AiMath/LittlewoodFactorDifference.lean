module

public import AiMath.LittlewoodSparseReversal

@[expose] public section

namespace AiMath.Littlewood
open Polynomial

noncomputable def factorInner (A : ℤ[X]) (d : ℕ) : ℤ[X] :=
  A-C (A.coeff 0)*reflect d A

/-- The companion difference (A-A†) B†, with ambient reversal degrees. -/
noncomputable def factorDifference (A B : ℤ[X]) (d e : ℕ) : ℤ[X] :=
  factorInner A d * (C (B.coeff 0)*reflect e B)

theorem factorInner_degree (A : ℤ[X]) (d : ℕ) (hA : A.natDegree≤d) :
    (factorInner A d).natDegree≤d := by
  apply (natDegree_sub_le A (C (A.coeff 0)*reflect d A)).trans
  apply max_le hA
  exact (natDegree_C_mul_le _ _).trans
    (natDegree_reflect_le.trans (max_le (le_refl d) hA))

theorem factorDifference_degree (A B : ℤ[X]) (d e : ℕ)
    (hA : A.natDegree≤d) (hB : B.natDegree≤e) :
    (factorDifference A B d e).natDegree≤d+e := by
  apply natDegree_mul_le.trans
  apply Nat.add_le_add (factorInner_degree A d hA)
  exact (natDegree_C_mul_le _ _).trans
    (natDegree_reflect_le.trans (max_le (le_refl e) hB))

/-- The other exposed end is exactly the ambient reversal of the difference.
No equality of its actual degree with d+e is needed. -/
theorem reflect_factorDifference (A B : ℤ[X]) (d e : ℕ)
    (hA : A.natDegree≤d) (hB : B.natDegree≤e) :
    reflect (d+e) (factorDifference A B d e) =
      reflect d A * (C (B.coeff 0)*B) - (C (A.coeff 0)*A)*(C (B.coeff 0)*B) := by
  have hBd : (C (B.coeff 0)*reflect e B).natDegree≤e :=
    (natDegree_C_mul_le _ _).trans (natDegree_reflect_le.trans (max_le (le_refl e) hB))
  unfold factorDifference
  rw [reflect_mul _ _ (factorInner_degree A d hA) hBd]
  unfold factorInner
  rw [reflect_sub, reflect_C_mul, reflect_reflect, reflect_C_mul, reflect_reflect]
  ring

/-- The difference equals Q-P† for the corresponding normalized companion. -/
theorem factorDifference_expansion (A B : ℤ[X]) (d e : ℕ) :
    factorDifference A B d e =
      A*(C (B.coeff 0)*reflect e B) - C (A.coeff 0*B.coeff 0)*(reflect d A*reflect e B) := by
  unfold factorDifference factorInner
  rw [C_mul]
  ring

theorem factorDifference_large_divisor (A B : ℤ[X]) (d e : ℕ)
    (hA : A.natDegree≤d) (hB : B.natDegree≤e) :
    B ∣ reflect (d+e) (factorDifference A B d e) :=
  large_divisor_after_reversal (factorInner A d) B (B.coeff 0) d e
    (factorInner_degree A d hA) hB

#print axioms reflect_factorDifference
#print axioms factorDifference_large_divisor
end AiMath.Littlewood
