module

public import AiMath.LittlewoodExceptionalNorm
public import AiMath.LittlewoodFinitePrescriptions
public import AiMath.LittlewoodIntegralProducts

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped Classical

/-- Actual normalized factor products have simultaneous finite prescriptions
on a common symmetric exception set. Its size is controlled by the norm and
by E from the fixed binary reductions. -/
theorem integral_factor_prescription_data {d e : ℕ}
    (a U : Fin d → Bool) (b V : Fin e → Bool) (A B : ℤ[X])
    (hA : A.Monic) (hB : B.Monic) (hd : A.natDegree=d) (he : B.natDegree=e)
    (ha : liftPolynomial a U=A.map (Int.castRingHom (ZMod 4)))
    (hb : liftPolynomial b V=B.map (Int.castRingHom (ZMod 4)))
    (v : Fin (d+e) → Bool) (hAB : A*B=signPolynomial v) :
    ∃ (T : Finset ℕ) (r : FiniteFourPrescription T),
      T⊆Finset.range (d+e+1) ∧ 4*T.card≤9*companionEvenCount a b ∧
      (∀ q ρ, (q,ρ) ∈
        [((C (A.coeff 0)*A)*(C (B.coeff 0)*B),extendFinitePrescription T (r 0)),
         (A.reverse*B.reverse,extendFinitePrescription T (r 1)),
         ((C (A.coeff 0)*A)*B.reverse,extendFinitePrescription T (r 2)),
         (A.reverse*(C (B.coeff 0)*B),extendFinitePrescription T (r 3))] →
        (∀ j≤d+e, j∈T → ρ j=(q.coeff j:ZMod 8)) ∧
        (∀ j≤d+e, j∉T → q.coeff j=1 ∨ q.coeff j= -1)) := by
  let N := d+e
  let P := signPolynomial v
  let Q := A*reflect e B
  let T := symmetricExceptionSet N Q
  have hPsign (j : ℕ) (hj : j≤N) : P.coeff j=1 ∨ P.coeff j= -1 := by
    by_cases hjn : j<d+e
    · exact (signPolynomial_spec v).2.1 j hjn
    · have hje : j=d+e := by omega
      left
      simpa only [hje] using (signPolynomial_spec v).1
  obtain ⟨hA0,hB0⟩ := factor_constant_signs P A B (hPsign 0 (Nat.zero_le _)) hAB
  let p : Fin 4 → ℤ[X] := ![(C (A.coeff 0)*A)*(C (B.coeff 0)*B),
    A.reverse*B.reverse,(C (A.coeff 0)*A)*B.reverse,A.reverse*(C (B.coeff 0)*B)]
  have hAr : A.reverse=reflect d A := by rw [← hd]; rfl
  have hBr : B.reverse=reflect e B := by rw [← he]; rfl
  have hph : A.reverse*B.reverse=reflect N P := by
    rw [hAr,hBr,← reflect_mul A B hd.le he.le,hAB]
  have hpl : (C (A.coeff 0)*A)*(C (B.coeff 0)*B)=C (A.coeff 0*B.coeff 0)*P := by
    dsimp only [P]
    rw [C_mul,← hAB]
    ring
  have hql : (C (A.coeff 0)*A)*B.reverse=C (A.coeff 0)*Q := by
    rw [hBr]; dsimp [Q]; ring
  have hqh : A.reverse*(C (B.coeff 0)*B)=C (B.coeff 0)*reflect N Q := by
    have hr : (reflect e B).natDegree≤e := natDegree_reflect_le.trans (max_le (le_refl e) he.le)
    dsimp [Q]
    rw [reflect_mul A (reflect e B) hd.le hr,reflect_reflect,← hAr]
    ring
  have hs : ∀ i j, j≤N → j∉T → (p i).coeff j=1 ∨ (p i).coeff j= -1 := by
    intro i j hj hjT
    obtain ⟨hqlsign,hqhsign⟩ := sign_outside_symmetricExceptionSet N Q j hj hjT
    fin_cases i
    · change ((C (A.coeff 0)*A)*(C (B.coeff 0)*B)).coeff j=1 ∨ ((C (A.coeff 0)*A)*(C (B.coeff 0)*B)).coeff j= -1
      rw [hpl]
      exact sign_scalar_coefficient _ P j (sign_mul_sign hA0 hB0) (hPsign j hj)
    · change (A.reverse*B.reverse).coeff j=1 ∨ (A.reverse*B.reverse).coeff j= -1
      rw [hph,coeff_reflect,revAt_le hj]
      exact hPsign (N-j) (by omega)
    · change ((C (A.coeff 0)*A)*B.reverse).coeff j=1 ∨ ((C (A.coeff 0)*A)*B.reverse).coeff j= -1
      rw [hql]
      exact sign_scalar_coefficient _ Q j hA0 hqlsign
    · change (A.reverse*(C (B.coeff 0)*B)).coeff j=1 ∨ (A.reverse*(C (B.coeff 0)*B)).coeff j= -1
      rw [hqh]
      apply sign_scalar_coefficient _ _ j hB0
      rw [coeff_reflect,revAt_le hj]
      exact hqhsign
  obtain ⟨r,hr⟩ := four_polynomial_prescription_coverage N T p hs
  refine ⟨T,r,symmetricExceptionSet_le_window N Q,?_,?_⟩
  · exact integral_symmetric_exception_budget a U b V A B hd.le he.le ha hb v hAB
  · exact hr

/-- The finite data above supplies the compatibility event used by the local
probability bounds, while retaining the actual polynomial data separately. -/
theorem integral_factor_prescription_coverage {d e : ℕ}
    (a U : Fin d → Bool) (b V : Fin e → Bool) (A B : ℤ[X])
    (hA : A.Monic) (hB : B.Monic) (hd : A.natDegree=d) (he : B.natDegree=e)
    (ha : liftPolynomial a U=A.map (Int.castRingHom (ZMod 4)))
    (hb : liftPolynomial b V=B.map (Int.castRingHom (ZMod 4)))
    (v : Fin (d+e) → Bool) (hAB : A*B=signPolynomial v) :
    ∃ (T : Finset ℕ) (r : FiniteFourPrescription T),
      T⊆Finset.range (d+e+1) ∧ 4*T.card≤9*companionEvenCount a b ∧
      Nonempty (CompatibleProducts a U b V (d+e) T
        (extendFinitePrescription T (r 0)) (extendFinitePrescription T (r 1))
        (extendFinitePrescription T (r 2)) (extendFinitePrescription T (r 3))) := by
  obtain ⟨T,r,hT,hcard,hp⟩ := integral_factor_prescription_data a U b V A B hA hB hd he ha hb v hAB
  have hP0 : (signPolynomial v).coeff 0=1 ∨ (signPolynomial v).coeff 0= -1 := by
    by_cases hN : 0<d+e
    · exact (signPolynomial_spec v).2.1 0 hN
    · left
      have hN0 : d+e=0 := by omega
      simpa only [hN0] using (signPolynomial_spec v).1
  obtain ⟨hA0,hB0⟩ := factor_constant_signs (signPolynomial v) A B hP0 hAB
  exact ⟨T,r,hT,hcard,integral_factors_compatible a U b V A B hA hB hd he hA0 hB0 ha hb
    (d+e) T (extendFinitePrescription T (r 0)) (extendFinitePrescription T (r 1))
    (extendFinitePrescription T (r 2)) (extendFinitePrescription T (r 3)) hp⟩

#print axioms integral_factor_prescription_data
#print axioms integral_factor_prescription_coverage
end AiMath.Littlewood
