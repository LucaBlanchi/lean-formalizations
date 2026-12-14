module

public import AiMath.LittlewoodCompatibleProducts
public import AiMath.LittlewoodFactorSigns

@[expose] public section

namespace AiMath.Littlewood
open Polynomial

/-- The four normalized products attached to actual monic integer factors
produce the integral data used in the probability estimate. Only finite
coefficient-window sign conditions are required. -/
noncomputable def integralFactorProducts {d e : ℕ}
    (a U : Fin d → Bool) (b V : Fin e → Bool) (A B : ℤ[X])
    (hA : A.Monic) (hB : B.Monic) (hd : A.natDegree=d) (he : B.natDegree=e)
    (hA0 : A.coeff 0=1 ∨ A.coeff 0= -1) (hB0 : B.coeff 0=1 ∨ B.coeff 0= -1)
    (ha : liftPolynomial a U=A.map (Int.castRingHom (ZMod 4)))
    (hb : liftPolynomial b V=B.map (Int.castRingHom (ZMod 4)))
    (N : ℕ) (T : Finset ℕ) (rpl rph rql rqh : ℕ → ZMod 8)
    (hp : ∀ p r, (p,r) ∈
      [((C (A.coeff 0)*A)*(C (B.coeff 0)*B),rpl),
       (A.reverse*B.reverse,rph),
       ((C (A.coeff 0)*A)*B.reverse,rql),
       (A.reverse*(C (B.coeff 0)*B),rqh)] →
      (∀ i ≤ N, i ∈ T → r i=(p.coeff i : ZMod 8)) ∧
      (∀ i ≤ N, i ∉ T → p.coeff i=1 ∨ p.coeff i= -1)) :
    CompatibleProducts a U b V N T rpl rph rql rqh := by
  have hAL : (C (A.coeff 0)*A).coeff 0=1 := by
    rw [coeff_C_mul]
    rcases hA0 with h | h <;> rw [h] <;> norm_num
  have hBL : (C (B.coeff 0)*B).coeff 0=1 := by
    rw [coeff_C_mul]
    rcases hB0 with h | h <;> rw [h] <;> norm_num
  have hAH : A.reverse.coeff 0=1 := by rw [coeff_zero_reverse]; exact hA
  have hBH : B.reverse.coeff 0=1 := by rw [coeff_zero_reverse]; exact hB
  have mAL : (C (A.coeff 0)*A).map (Int.castRingHom (ZMod 4))=endLift a U false :=
    (lowLift_of_integral a U A ha).symm
  have mBL : (C (B.coeff 0)*B).map (Int.castRingHom (ZMod 4))=endLift b V false :=
    (lowLift_of_integral b V B hb).symm
  have mAH : A.reverse.map (Int.castRingHom (ZMod 4))=endLift a U true :=
    (highLift_of_integral a U A hd ha).symm
  have mBH : B.reverse.map (Int.castRingHom (ZMod 4))=endLift b V true :=
    (highLift_of_integral b V B he hb).symm
  exact {
    pl := (C (A.coeff 0)*A)*(C (B.coeff 0)*B)
    ph := A.reverse*B.reverse
    ql := (C (A.coeff 0)*A)*B.reverse
    qh := A.reverse*(C (B.coeff 0)*B)
    pl_zero := by rw [mul_coeff_zero, hAL, hBL]; norm_num
    ph_zero := by rw [mul_coeff_zero, hAH, hBH]; norm_num
    ql_zero := by rw [mul_coeff_zero, hAL, hBH]; norm_num
    qh_zero := by rw [mul_coeff_zero, hAH, hBL]; norm_num
    identity := by ring
    pl_map := by rw [Polynomial.map_mul, mAL, mBL]
    ph_map := by rw [Polynomial.map_mul, mAH, mBH]
    ql_map := by rw [Polynomial.map_mul, mAL, mBH]
    qh_map := by rw [Polynomial.map_mul, mAH, mBL]
    prescribed := hp
  }

theorem integral_factors_compatible {d e : ℕ}
    (a U : Fin d → Bool) (b V : Fin e → Bool) (A B : ℤ[X])
    (hA : A.Monic) (hB : B.Monic) (hd : A.natDegree=d) (he : B.natDegree=e)
    (hA0 : A.coeff 0=1 ∨ A.coeff 0= -1) (hB0 : B.coeff 0=1 ∨ B.coeff 0= -1)
    (ha : liftPolynomial a U=A.map (Int.castRingHom (ZMod 4)))
    (hb : liftPolynomial b V=B.map (Int.castRingHom (ZMod 4)))
    (N : ℕ) (T : Finset ℕ) (rpl rph rql rqh : ℕ → ZMod 8)
    (hp : ∀ p r, (p,r) ∈
      [((C (A.coeff 0)*A)*(C (B.coeff 0)*B),rpl),
       (A.reverse*B.reverse,rph),
       ((C (A.coeff 0)*A)*B.reverse,rql),
       (A.reverse*(C (B.coeff 0)*B),rqh)] →
      (∀ i ≤ N, i ∈ T → r i=(p.coeff i : ZMod 8)) ∧
      (∀ i ≤ N, i ∉ T → p.coeff i=1 ∨ p.coeff i= -1)) :
    Nonempty (CompatibleProducts a U b V N T rpl rph rql rqh) :=
  ⟨integralFactorProducts a U b V A B hA hB hd he hA0 hB0 ha hb N T rpl rph rql rqh hp⟩

#print axioms integralFactorProducts
#print axioms integral_factors_compatible
end AiMath.Littlewood
