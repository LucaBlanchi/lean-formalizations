module

public import AiMath.LittlewoodWindowNorm
public import AiMath.LittlewoodFactorDifference

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped BigOperators

theorem companion_reciprocal_identity (A B : ℤ[X]) (d e : ℕ)
    (hA : A.natDegree≤d) (hB : B.natDegree≤e) (hB0 : B.coeff 0*B.coeff 0=1) :
    (A*B)*reflect (d+e) (A*B) =
      (A*(C (B.coeff 0)*reflect e B))*reflect (d+e) (A*(C (B.coeff 0)*reflect e B)) := by
  have hBd : (C (B.coeff 0)*reflect e B).natDegree≤e :=
    (natDegree_C_mul_le _ _).trans (natDegree_reflect_le.trans (max_le (le_refl e) hB))
  have hCB : (C (B.coeff 0) : ℤ[X])*C (B.coeff 0)=1 := by rw [← C_mul,hB0,C_1]
  rw [reflect_mul _ _ hA hB,reflect_mul _ _ hA hBd,reflect_C_mul,reflect_reflect]
  symm
  calc
    _ = (C (B.coeff 0)*C (B.coeff 0))*((A*B)*(reflect d A*reflect e B)) := by ring
    _ = _ := by rw [hCB,one_mul]

/-- The companion and the signed reversal have the same squared coefficient
norm as the original sign polynomial, so their difference has norm at most
twice that of the original polynomial. -/
theorem factorDifference_squareWindow (A B : ℤ[X]) (d e : ℕ)
    (hA : A.natDegree≤d) (hB : B.natDegree≤e)
    (hA0 : A.coeff 0*A.coeff 0=1) (hB0 : B.coeff 0*B.coeff 0=1)
    (hp : squareWindow (A*B) (d+e)=(d+e+1:ℤ)) :
    squareWindow (factorDifference A B d e) (d+e)≤4*(d+e+1:ℤ) := by
  have hs : (A.coeff 0*B.coeff 0)*(A.coeff 0*B.coeff 0)=1 := by
    calc
      _ = (A.coeff 0*A.coeff 0)*(B.coeff 0*B.coeff 0) := by ring
      _ = 1 := by rw [hA0,hB0]; norm_num
  have hq : squareWindow (A*(C (B.coeff 0)*reflect e B)) (d+e)=(d+e+1:ℤ) :=
    (reciprocal_identity_squareWindow _ _ _ (companion_reciprocal_identity A B d e hA hB hB0)).symm.trans hp
  have hr : squareWindow (C (A.coeff 0*B.coeff 0)*reflect (d+e) (A*B)) (d+e)=(d+e+1:ℤ) := by
    rw [unit_squareWindow _ _ _ hs,reflect_squareWindow]
    exact hp
  have hD : factorDifference A B d e =
      A*(C (B.coeff 0)*reflect e B)-C (A.coeff 0*B.coeff 0)*reflect (d+e) (A*B) := by
    rw [factorDifference_expansion,reflect_mul _ _ hA hB]
  rw [hD]
  exact difference_squareWindow _ _ _ hr hq

/-- Squared form of ||Q-P†||₂≤2 sqrt(n+1), on the whole polynomial support. -/
theorem factorDifference_square_sum_of_sign_factorization (A B : ℤ[X]) (d e : ℕ)
    (hA : A.natDegree≤d) (hB : B.natDegree≤e)
    (hA0 : A.coeff 0*A.coeff 0=1) (hB0 : B.coeff 0*B.coeff 0=1)
    (v : Fin (d+e) → Bool) (hp : A*B=signPolynomial v) :
    (∑ i ∈ (factorDifference A B d e).support, (factorDifference A B d e).coeff i^2) ≤
      4*(d+e+1:ℤ) := by
  rw [← squareWindow_eq_support_sum _ _ (factorDifference_degree A B d e hA hB)]
  apply factorDifference_squareWindow A B d e hA hB hA0 hB0
  rw [hp]
  exact signPolynomial_squareWindow v

#print axioms companion_reciprocal_identity
#print axioms factorDifference_square_sum_of_sign_factorization
end AiMath.Littlewood
