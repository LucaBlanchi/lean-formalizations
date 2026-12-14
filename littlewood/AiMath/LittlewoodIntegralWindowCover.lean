module

public import AiMath.LittlewoodIntegralPrescriptionCover
public import AiMath.LittlewoodWindowPrescriptions

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped Classical

/-- Actual integral factors are covered by the finite word space used in the
entropy count, with both the common exception set and all residues preserved. -/
theorem integral_factor_window_coverage {d e : ℕ}
    (a U : Fin d → Bool) (b V : Fin e → Bool) (A B : ℤ[X])
    (hA : A.Monic) (hB : B.Monic) (hd : A.natDegree=d) (he : B.natDegree=e)
    (ha : liftPolynomial a U=A.map (Int.castRingHom (ZMod 4)))
    (hb : liftPolynomial b V=B.map (Int.castRingHom (ZMod 4)))
    (v : Fin (d+e) → Bool) (hAB : A*B=signPolynomial v) :
    ∃ w : WindowPrescription (d+e), 4*(windowExceptionSet w).card≤9*companionEvenCount a b ∧
      Nonempty (CompatibleProducts a U b V (d+e) (windowExceptionSet w)
        (windowResidue w 0) (windowResidue w 1) (windowResidue w 2) (windowResidue w 3)) := by
  obtain ⟨T,r,hT,hcard,hc⟩ := integral_factor_prescription_coverage a U b V A B hA hB hd he ha hb v hAB
  let w := encodeWindowPrescription (d+e) T r
  have hw : windowExceptionSet w=T := encodeWindowPrescription_set (d+e) T hT r
  have hr (i : Fin 4) : windowResidue w i=extendFinitePrescription T (r i) :=
    encodeWindowPrescription_residue (d+e) T hT r i
  refine ⟨w,?_,?_⟩
  · rwa [hw]
  · simpa only [hw,hr] using hc

#print axioms integral_factor_window_coverage
end AiMath.Littlewood
