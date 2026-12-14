module

public import AiMath.LittlewoodFactorDifference

@[expose] public section

namespace AiMath.Littlewood
open Polynomial

/-- The lower-end difference differs from Q-P† only by the unit P(0). -/
theorem factorDifference_lower (A B : ℤ[X]) (d e : ℕ)
    (hA0 : A.coeff 0*A.coeff 0=1) (hB0 : B.coeff 0*B.coeff 0=1) :
    (C (A.coeff 0)*A)*reflect e B - reflect d A*reflect e B =
      C (A.coeff 0*B.coeff 0)*factorDifference A B d e := by
  have hCA : (C (A.coeff 0) : ℤ[X])*C (A.coeff 0)=1 := by rw [← C_mul,hA0,C_1]
  have hCB : (C (B.coeff 0) : ℤ[X])*C (B.coeff 0)=1 := by rw [← C_mul,hB0,C_1]
  symm
  unfold factorDifference factorInner
  rw [C_mul]
  calc
    _ = C (A.coeff 0)*(C (B.coeff 0)*C (B.coeff 0))*A*reflect e B -
        (C (A.coeff 0)*C (A.coeff 0))*(C (B.coeff 0)*C (B.coeff 0))*reflect d A*reflect e B := by ring
    _ = _ := by rw [hCA,hCB]; ring

theorem factorDifference_coeff_zero (A B : ℤ[X]) (d e : ℕ) (hAd : A.coeff d=1) :
    (factorDifference A B d e).coeff 0=0 := by
  unfold factorDifference factorInner
  rw [mul_coeff_zero,coeff_sub,coeff_C_mul,coeff_reflect,revAt_zero,hAd]
  ring

/-- Both endpoint coefficients vanish even if the actual degree drops. -/
theorem factorDifference_coeff_top (A B : ℤ[X]) (d e : ℕ)
    (hA : A.natDegree≤d) (hB : B.natDegree≤e)
    (hAd : A.coeff d=1) (hA0 : A.coeff 0*A.coeff 0=1) :
    (factorDifference A B d e).coeff (d+e)=0 := by
  have h := congrArg (fun p : ℤ[X] => p.coeff 0) (reflect_factorDifference A B d e hA hB)
  simpa only [coeff_reflect,revAt_zero,coeff_sub,mul_coeff_zero,coeff_C_mul,coeff_C_zero,
    hAd,hA0,one_mul,sub_self] using h

theorem factorDifference_nonzero (A B : ℤ[X]) (d e : ℕ)
    (h : A*(C (B.coeff 0)*reflect e B) ≠
      C (A.coeff 0*B.coeff 0)*(reflect d A*reflect e B)) :
    factorDifference A B d e≠0 := by
  rw [factorDifference_expansion]
  exact sub_ne_zero.mpr h

#print axioms factorDifference_lower
#print axioms factorDifference_coeff_top
end AiMath.Littlewood
