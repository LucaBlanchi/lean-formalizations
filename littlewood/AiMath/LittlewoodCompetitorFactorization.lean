module

public import AiMath.LittlewoodCommonFactors
public import AiMath.LittlewoodReciprocalAlgebra

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped Classical

/-- The constant coefficient of a monic polynomial is visible in the
constant coefficient of its reciprocal product. -/
theorem equal_autocorrelation_constant {P Q : ℤ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (h : Q*Q.reverse=P*P.reverse) : Q.coeff 0=P.coeff 0 := by
  have hc := congrArg (fun p : ℤ[X] => p.coeff 0) h
  simpa only [mul_coeff_zero,coeff_zero_reverse,hP.leadingCoeff,hQ.leadingCoeff,mul_one] using hc

/-- Cancel the common factor using only domain cancellation and ordinary
multiplicativity of reversal. -/
theorem cancel_common_reciprocal_product (A B C : ℤ[X]) (hA : A≠0)
    (h : (A*C)*(A*C).reverse=(A*B)*(A*B).reverse) :
    B*B.reverse=C*C.reverse := by
  apply mul_left_cancel₀ (mul_ne_zero hA (reverse_eq_zero.not.mpr hA))
  calc
    (A*A.reverse)*(B*B.reverse) = (A*B)*(A*B).reverse := by
      rw [reverse_mul_of_domain]; ring
    _ = (A*C)*(A*C).reverse := h.symm
    _ = (A*A.reverse)*(C*C.reverse) := by
      rw [reverse_mul_of_domain]; ring

/-- Relatively prime integer cofactors with the same autocorrelation are
normalized reciprocals. Relatively prime means no common nonunit divisor,
not the stronger integral Bezout condition. -/
theorem relPrime_equal_autocorrelation_normalized {B C : ℤ[X]}
    (hB : B.Monic) (hC : C.Monic) (hdeg : B.natDegree=C.natDegree)
    (h0 : C.coeff 0*C.coeff 0=1) (hcop : IsRelPrime B C)
    (h : B*B.reverse=C*C.reverse) : C=normalizedReciprocal B := by
  have hdiv : B ∣ C*C.reverse := by rw [← h]; exact dvd_mul_right _ _
  have hdvd : B ∣ C.reverse := hcop.dvd_of_dvd_mul_left hdiv
  have hnormdvd : B ∣ normalizedReciprocal C := by
    exact dvd_mul_of_dvd_right hdvd _
  have heq : normalizedReciprocal C=B := eq_of_monic_of_dvd_of_natDegree_le
    hB (normalizedReciprocal_monic C h0) hnormdvd (by rw [normalizedReciprocal_degree C h0,hdeg])
  calc
    C = normalizedReciprocal (normalizedReciprocal C) := (normalizedReciprocal_invol C hC h0).symm
    _ = normalizedReciprocal B := congrArg normalizedReciprocal heq

/-- Every nontrivial monic integral competitor comes from reversing one
nonconstant factor of P. Competitor coefficients are unrestricted integers. -/
theorem integral_competitor_factorization {P Q : ℤ[X]}
    (hP : P.Monic) (hQ : Q.Monic) (hdeg : Q.natDegree=P.natDegree)
    (hP0 : P.coeff 0=1 ∨ P.coeff 0= -1)
    (h : Q*Q.reverse=P*P.reverse) (hne : Q≠P) (hrev : Q≠normalizedReciprocal P) :
    ∃ A B : ℤ[X], A.Monic ∧ B.Monic ∧ P=A*B ∧ Q=A*normalizedReciprocal B ∧
      0<A.natDegree ∧ 0<B.natDegree := by
  obtain ⟨A,B,C,hA,hB,hC,hAB,hAC,hcop⟩ := monic_common_factor_relPrime hP hQ
  have hQ0 : Q.coeff 0=1 ∨ Q.coeff 0= -1 := by
    rw [equal_autocorrelation_constant hP hQ h]; exact hP0
  obtain ⟨_ha0,hc0⟩ := factor_constant_signs Q A C hQ0 hAC.symm
  have hCsq : C.coeff 0*C.coeff 0=1 := by rcases hc0 with hc | hc <;> rw [hc] <;> norm_num
  have hde : B.natDegree=C.natDegree := by
    have hp := congrArg Polynomial.natDegree hAB
    have hq := congrArg Polynomial.natDegree hAC
    rw [hA.natDegree_mul hB] at hp
    rw [hA.natDegree_mul hC] at hq
    omega
  have hprod : B*B.reverse=C*C.reverse := by
    apply cancel_common_reciprocal_product A B C hA.ne_zero
    rw [← hAB,← hAC]; exact h
  have hc : C=normalizedReciprocal B :=
    relPrime_equal_autocorrelation_normalized hB hC hde hCsq hcop hprod
  have hform : Q=A*normalizedReciprocal B := by rw [hAC,hc]
  refine ⟨A,B,hA,hB,hAB,hform,?_,?_⟩
  · by_contra hn
    have ha : A=1 := hA.natDegree_eq_zero.mp (by omega)
    apply hrev
    have hp : P=B := by simpa only [ha,one_mul] using hAB
    have hq : Q=normalizedReciprocal B := by simpa only [ha,one_mul] using hform
    rw [hp]
    exact hq
  · by_contra hn
    have hb : B=1 := hB.natDegree_eq_zero.mp (by omega)
    have hp : P=A := by simpa only [hb,mul_one] using hAB
    have hrone : (1:ℤ[X]).reverse=1 := by simpa only [C_1] using (reverse_C (1:ℤ))
    have hq : Q=A := by simpa [hb,normalizedReciprocal,hrone] using hform
    exact hne (hq.trans hp.symm)

#print axioms integral_competitor_factorization
end AiMath.Littlewood
