module

public import AiMath.LittlewoodCompetitorFactorization

@[expose] public section

namespace AiMath.Littlewood
open Polynomial

/-- The nontrivial competitor family used by the local probability estimates,
with the smaller-degree factor first. -/
def HasOrderedCompanion (P : ℤ[X]) : Prop :=
  ∃ A B : ℤ[X], A.Monic ∧ B.Monic ∧ P=A*B ∧
    0<A.natDegree ∧ 0<B.natDegree ∧ A.natDegree≤B.natDegree ∧
    A*normalizedReciprocal B≠P ∧ A*normalizedReciprocal B≠normalizedReciprocal P

theorem normalizedReciprocal_injective_monic {P Q : ℤ[X]}
    (hP : P.Monic) (hQ : Q.Monic)
    (hP0 : P.coeff 0*P.coeff 0=1) (hQ0 : Q.coeff 0*Q.coeff 0=1)
    (h : normalizedReciprocal P=normalizedReciprocal Q) : P=Q := by
  have he := congrArg normalizedReciprocal h
  simpa only [normalizedReciprocal_invol P hP hP0,normalizedReciprocal_invol Q hQ hQ0] using he

/-- Order the factors by possibly replacing a competitor by its normalized
reciprocal. Both excluded trivial competitors stay excluded. -/
theorem integral_competitor_ordered {P Q : ℤ[X]}
    (hP : P.Monic) (hQ : Q.Monic) (hdeg : Q.natDegree=P.natDegree)
    (hP0 : P.coeff 0=1 ∨ P.coeff 0= -1)
    (h : Q*Q.reverse=P*P.reverse) (hne : Q≠P) (hrev : Q≠normalizedReciprocal P) :
    HasOrderedCompanion P := by
  obtain ⟨A,B,hA,hB,hAB,hQAB,hd,he⟩ :=
    integral_competitor_factorization hP hQ hdeg hP0 h hne hrev
  by_cases horder : A.natDegree≤B.natDegree
  · exact ⟨A,B,hA,hB,hAB,hd,he,horder,hQAB ▸ hne,hQAB ▸ hrev⟩
  have hPsq : P.coeff 0*P.coeff 0=1 := by
    rcases hP0 with hp | hp <;> rw [hp] <;> norm_num
  have hQsq : Q.coeff 0*Q.coeff 0=1 := by
    rw [equal_autocorrelation_constant hP hQ h]; exact hPsq
  obtain ⟨_,hb0⟩ := factor_constant_signs P A B hP0 hAB.symm
  have hBsq : B.coeff 0*B.coeff 0=1 := by
    rcases hb0 with hb | hb <;> rw [hb] <;> norm_num
  have hswap : B*normalizedReciprocal A=normalizedReciprocal Q := by
    rw [hQAB,normalizedReciprocal_mul,normalizedReciprocal_invol B hB hBsq,mul_comm]
  refine ⟨B,A,hB,hA,?_,he,hd,by omega,?_,?_⟩
  · rw [mul_comm]; exact hAB
  · rw [hswap]
    intro heq
    apply hrev
    calc
      Q = normalizedReciprocal (normalizedReciprocal Q) := (normalizedReciprocal_invol Q hQ hQsq).symm
      _ = normalizedReciprocal P := congrArg normalizedReciprocal heq
  · rw [hswap]
    intro heq
    exact hne (normalizedReciprocal_injective_monic hQ hP hQsq hPsq heq)

/-- Coverage of every competitor in the exact Theorem 1.3 event. -/
theorem hasIntegralCompetitor_ordered {N : ℕ} (v : Fin N → Bool)
    (hv : HasIntegralCompetitor N (signPolynomial v)) : HasOrderedCompanion (signPolynomial v) := by
  obtain ⟨Q,hQ,hdeg,h,hne,hrev⟩ := hv
  have hP : (signPolynomial v).Monic := by
    simpa only [signPolynomial,add_comm] using
      (monic_X_pow_add (ofFn_degree_lt (fun i : Fin N => sign (v i))))
  have hPdeg : (signPolynomial v).natDegree=N := by
    unfold signPolynomial
    rw [natDegree_add_eq_right_of_degree_lt]
    · simp
    · simpa only [degree_X_pow] using (ofFn_degree_lt (fun i : Fin N => sign (v i)))
  have hP0 : (signPolynomial v).coeff 0=1 ∨ (signPolynomial v).coeff 0= -1 := by
    by_cases hN : 0<N
    · exact (signPolynomial_spec v).2.1 0 hN
    · have hN0 : N=0 := by omega
      left
      simpa only [hN0] using (signPolynomial_spec v).1
  exact integral_competitor_ordered hP hQ (hdeg.trans hPdeg.symm) hP0 h hne hrev

#print axioms hasIntegralCompetitor_ordered
end AiMath.Littlewood
