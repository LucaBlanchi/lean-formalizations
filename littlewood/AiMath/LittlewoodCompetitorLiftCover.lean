module

public import AiMath.LittlewoodOrderedCompanion
public import AiMath.LittlewoodBinaryWordData

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped Classical

/-- Every monic integer factor has complete binary-word and modulo-four-lift
data at its actual degree. No coefficient or parity restrictions are added. -/
theorem monic_integer_word_lift (A : ℤ[X]) (hA : A.Monic) :
    ∃ a U : Fin A.natDegree → Bool,
      binaryPolynomial a=A.map (Int.castRingHom (ZMod 2)) ∧
      liftPolynomial a U=A.map (Int.castRingHom (ZMod 4)) := by
  obtain ⟨a,ha⟩ := binaryPolynomial_complete (A.map (Int.castRingHom (ZMod 2)))
    (hA.map _) (hA.natDegree_map _)
  have hr (i : Fin A.natDegree) : (A.coeff i.val:ZMod 2)=(bitInt (a i):ZMod 2) := by
    have hc := congrArg (fun p : (ZMod 2)[X] => p.coeff i.val) ha.symm
    simpa [binaryPolynomial,ofFn_coeff_eq_val_of_lt _ i.isLt,ne_of_lt i.isLt] using hc
  obtain ⟨U,hU⟩ := integral_factor_lift a A hA rfl hr
  exact ⟨a,U,ha,hU⟩

/-- All factors produced by the arbitrary-competitor reduction lie in the
same complete lift family used by the local probability estimates. -/
theorem ordered_companion_lift_data {P : ℤ[X]} (hv : HasOrderedCompanion P) :
    ∃ (A B : ℤ[X]) (a U : Fin A.natDegree → Bool) (b V : Fin B.natDegree → Bool),
      A.Monic ∧ B.Monic ∧ P=A*B ∧ 0<A.natDegree ∧ 0<B.natDegree ∧
      A.natDegree≤B.natDegree ∧
      binaryPolynomial a*binaryPolynomial b=P.map (Int.castRingHom (ZMod 2)) ∧
      liftPolynomial a U=A.map (Int.castRingHom (ZMod 4)) ∧
      liftPolynomial b V=B.map (Int.castRingHom (ZMod 4)) ∧
      A*normalizedReciprocal B≠P ∧ A*normalizedReciprocal B≠normalizedReciprocal P := by
  obtain ⟨A,B,hA,hB,hAB,hd,he,horder,hne,hrev⟩ := hv
  obtain ⟨a,U,ha,hU⟩ := monic_integer_word_lift A hA
  obtain ⟨b,V,hb,hV⟩ := monic_integer_word_lift B hB
  refine ⟨A,B,a,U,b,V,hA,hB,hAB,hd,he,horder,?_,hU,hV,hne,hrev⟩
  rw [ha,hb,← Polynomial.map_mul,← hAB]

/-- Exact coverage of the original event, with unrestricted integer
competitors, by the ordered integral factor and lift family. -/
theorem integral_competitor_complete_lift_cover {N : ℕ} (v : Fin N → Bool)
    (hv : HasIntegralCompetitor N (signPolynomial v)) :
    ∃ (A B : ℤ[X]) (a U : Fin A.natDegree → Bool) (b V : Fin B.natDegree → Bool),
      A.Monic ∧ B.Monic ∧ signPolynomial v=A*B ∧ 0<A.natDegree ∧ 0<B.natDegree ∧
      A.natDegree≤B.natDegree ∧ binaryPolynomial a*binaryPolynomial b=allOnes N ∧
      liftPolynomial a U=A.map (Int.castRingHom (ZMod 4)) ∧
      liftPolynomial b V=B.map (Int.castRingHom (ZMod 4)) ∧
      A*normalizedReciprocal B≠signPolynomial v ∧
      A*normalizedReciprocal B≠normalizedReciprocal (signPolynomial v) := by
  simpa only [signPolynomial_mod_two] using
    (ordered_companion_lift_data (hasIntegralCompetitor_ordered v hv))

#print axioms integral_competitor_complete_lift_cover
end AiMath.Littlewood
