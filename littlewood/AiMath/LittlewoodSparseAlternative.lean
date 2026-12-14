module

public import AiMath.LittlewoodIntegralProducts
public import AiMath.LittlewoodFactorDifferenceSupport
public import AiMath.LittlewoodCompanionNorm
public import AiMath.LittlewoodFactorDifferencePaper

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped BigOperators

/-- Finite deterministic form of the sparse alternative: a companion distinct from
the signed reversal produces a nonzero polynomial of controlled degree, squared norm
and support, whose reversal is divisible by the larger original factor. -/
theorem integral_factor_sparse_alternative (d k : ℕ)
    (a U : Fin d → Bool) (b V : Fin (k+1) → Bool) (A B : ℤ[X])
    (hA : A.Monic) (hB : B.Monic) (hd : A.natDegree=d) (he : B.natDegree=k+1)
    (horder : d≤k+1) (v : Fin (d+(k+1)) → Bool) (hAB : A*B=signPolynomial v)
    (ha : liftPolynomial a U=A.map (Int.castRingHom (ZMod 4)))
    (hb : liftPolynomial b V=B.map (Int.castRingHom (ZMod 4)))
    (T : Finset ℕ) (rpl rph rql rqh : ℕ → ZMod 8)
    (hp : ∀ p r, (p,r) ∈
      [((C (A.coeff 0)*A)*(C (B.coeff 0)*B),rpl),
       (A.reverse*B.reverse,rph),
       ((C (A.coeff 0)*A)*B.reverse,rql),
       (A.reverse*(C (B.coeff 0)*B),rqh)] →
      (∀ i ≤ d+(k+1), i ∈ T → r i=(p.coeff i : ZMod 8)) ∧
      (∀ i ≤ d+(k+1), i ∉ T → p.coeff i=1 ∨ p.coeff i= -1))
    (hneq : A*normalizedReciprocal B≠normalizedReciprocal (signPolynomial v)) :
    let D := factorDifference A B d (k+1)
    D≠0 ∧ D.natDegree≤d+(k+1) ∧
    (∑ i ∈ D.support, D.coeff i^2)≤4*(d+(k+1)+1:ℤ) ∧
    D.support.card≤d+1+2*(smallTargetActiveCount (endLift a U false) (endLift a U true)
      b V T (smallSchedule k (k/2) (le_refl _)) +
      ((smallSchedule k (k/2) (le_refl _)).filter (fun j => j.val∈T)).length) ∧
    B ∣ reflect (d+(k+1)) D ∧ d+(k+1)≤2*B.natDegree := by
  have hP0 : (signPolynomial v).coeff 0=1 ∨ (signPolynomial v).coeff 0= -1 :=
    (signPolynomial_spec v).2.1 0 (by omega)
  obtain ⟨hA0,hB0⟩ := factor_constant_signs (signPolynomial v) A B hP0 hAB
  have hsA : A.coeff 0*A.coeff 0=1 := by
    rcases hA0 with h | h <;> rw [h] <;> norm_num
  have hsB : B.coeff 0*B.coeff 0=1 := by
    rcases hB0 with h | h <;> rw [h] <;> norm_num
  let c := integralFactorProducts a U b V A B hA hB hd he hA0 hB0 ha hb
    (d+(k+1)) T rpl rph rql rqh hp
  have hAr : reflect d A=A.reverse := by rw [← hd]; rfl
  have hBr : reflect (k+1) B=B.reverse := by rw [← he]; rfl
  have hpl : c.pl=(C (A.coeff 0)*A)*(C (B.coeff 0)*B) := rfl
  have hph : c.ph=reflect d A*reflect (k+1) B := by
    change A.reverse*B.reverse=reflect d A*reflect (k+1) B
    rw [hAr,hBr]
  have hql : c.ql=(C (A.coeff 0)*A)*reflect (k+1) B := by
    change (C (A.coeff 0)*A)*B.reverse=(C (A.coeff 0)*A)*reflect (k+1) B
    rw [hBr]
  have hqh : c.qh=reflect d A*(C (B.coeff 0)*B) := by
    change A.reverse*(C (B.coeff 0)*B)=reflect d A*(C (B.coeff 0)*B)
    rw [hAr]
  have hAd : A.coeff d=1 := by rw [← hd]; exact hA
  have hs := factorDifference_support_bound c A B hd.le he.le hAd hsA hsB hpl hph hql hqh
    (le_refl (k/2))
  have hmiddle : d+(k+1)-2*(k/2)-1≤d+1 := by omega
  have hDnz : factorDifference A B d (k+1)≠0 := by
    rw [factorDifference_eq_companion_difference A B d (k+1) hA hB hd he,hAB]
    exact sub_ne_zero.mpr hneq
  refine ⟨hDnz,
    factorDifference_degree A B d (k+1) hd.le he.le,
    factorDifference_square_sum_of_sign_factorization A B d (k+1) hd.le he.le hsA hsB v hAB,
    ?_,factorDifference_large_divisor A B d (k+1) hd.le he.le,?_⟩
  · omega
  · omega

#print axioms integral_factor_sparse_alternative
end AiMath.Littlewood
