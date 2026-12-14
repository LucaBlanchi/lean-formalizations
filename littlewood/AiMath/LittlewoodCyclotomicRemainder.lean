module

public import AiMath.LittlewoodIntegerCompanion
public import AiMath.LittlewoodSignedReciprocalDivisor
public import OdlyzkoPoonen.Polynomial.CyclotomicProductDivisors
public import OdlyzkoPoonen.Polynomial.RationalReducibility

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen

/-- Outside the two proved exceptional events, the full noncyclotomic
remainder is one or irreducible. Repeated cyclotomic factors are retained. -/
theorem signed_cyclotomic_remainder_one_or_irreducible {N : ℕ} {P Φ R : ℤ[X]}
    (hPdeg : P.natDegree=N) (hP0 : P.coeff 0=1 ∨ P.coeff 0= -1)
    (hPR : P=Φ*R) (hΦ : IsCyclotomicProduct Φ) (hR : R.Monic)
    (hcyc : ¬HasCyclotomicDivisor R) (hcomp : ¬HasIntegralCompetitor N P)
    (hbad : ¬HasSignedNoncyclotomicReciprocalDivisor P) : R=1 ∨ Irreducible R := by
  by_cases hR1 : R=1
  · exact Or.inl hR1
  right
  by_contra hred
  have hRpos : 0<R.natDegree := by
    by_contra hn
    exact hR1 (hR.natDegree_eq_zero.mp (by omega))
  obtain ⟨A,B,hA,hB,hAB,hAd,hBd⟩ := monic_factors_of_reducibleOverRat hR hRpos
    ((monic_reducibleOverRat_iff hR).mpr hred)
  have hAR : A ∣ R := ⟨B,hAB⟩
  have hBR : B ∣ R := ⟨A,by rw [hAB,mul_comm]⟩
  have hRP : R ∣ P := ⟨Φ,by rw [hPR,mul_comm]⟩
  have hAnotprod : ¬IsCyclotomicProduct A :=
    not_isCyclotomicProduct_of_monic_nonconstant_noncyclotomic hA hAd
      (fun h => hcyc (h.of_dvd hAR))
  have hΦBnotprod : ¬IsCyclotomicProduct (Φ*B) := by
    intro hprod
    have hbcyc := hprod.hasCyclotomicDivisor_of_monic_nonconstant_dvd hB hBd
      (show B ∣ Φ*B from dvd_mul_left _ _)
    exact hcyc (hbcyc.of_dvd hBR)
  have hArev : A≠normalizedReciprocal A := by
    intro he
    exact hbad ⟨A,hA,hAR.trans hRP,he.symm,hAnotprod⟩
  have hPAB : P=A*(Φ*B) := by rw [hPR,hAB]; ring
  have hΦBP : Φ*B ∣ P := ⟨A,by rw [hPAB,mul_comm]⟩
  have hΦBrev : Φ*B≠normalizedReciprocal (Φ*B) := by
    intro he
    exact hbad ⟨Φ*B,hΦ.monic.mul hB,hΦBP,he.symm,hΦBnotprod⟩
  exact hcomp (hasIntegralCompetitor_of_nonreciprocal_factors hA (hΦ.monic.mul hB) hPdeg hP0
    hPAB.symm hArev hΦBrev)

/-- Every sampled polynomial has a full cyclotomic decomposition whose
remainder is one or irreducible outside the two exceptional events. -/
theorem sign_polynomial_cyclotomic_remainder {N : ℕ} (v : Fin N → Bool)
    (hcomp : ¬HasIntegralCompetitor N (signPolynomial v))
    (hbad : ¬HasSignedNoncyclotomicReciprocalDivisor (signPolynomial v)) :
    ∃ Φ R : ℤ[X], signPolynomial v=Φ*R ∧ IsCyclotomicProduct Φ ∧ R.Monic ∧
      ¬HasCyclotomicDivisor R ∧ (R=1 ∨ Irreducible R) := by
  obtain ⟨Φ,R,hPR,hΦ,hR,hcyc⟩ := exists_cyclotomic_factorization (signPolynomial_monic v)
  exact ⟨Φ,R,hPR,hΦ,hR,hcyc,signed_cyclotomic_remainder_one_or_irreducible
    (signPolynomial_natDegree v) (signPolynomial_constant_sign v) hPR hΦ hR hcyc hcomp hbad⟩

#print axioms sign_polynomial_cyclotomic_remainder
end AiMath.Littlewood
