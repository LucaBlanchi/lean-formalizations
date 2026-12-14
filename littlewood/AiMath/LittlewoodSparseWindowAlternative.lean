module

public import AiMath.LittlewoodIntegralWindowCover
public import AiMath.LittlewoodSparseEvent

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped Classical

/-- Each selected index is visited once, so exceptional reveal steps cost at
most the cardinality of the common exception set. -/
theorem smallSchedule_exception_count (k m : ℕ) (hm : m≤k/2) (T : Finset ℕ) :
    ((smallSchedule k m hm).filter (fun j => j.val∈T)).length≤T.card := by
  have he := smallSchedule_filter_card k m hm (fun j => decide (j∈T))
  rw [he]
  apply Finset.card_le_card
  intro j hj
  exact of_decide_eq_true (Finset.mem_filter.mp hj).2

/-- Every actual small-factor companion is either in the finite high-activity
union or in the single sparse-large-divisor event. The latter is not unioned
again over prescriptions or binary factorizations. -/
theorem integral_small_factor_window_or_sparse (d k s r ℓ : ℕ)
    (a U : Fin d → Bool) (b V : Fin (k+1) → Bool) (A B : ℤ[X])
    (hA : A.Monic) (hB : B.Monic) (hd : A.natDegree=d) (he : B.natDegree=k+1)
    (horder : d≤k+1) (v : Fin (d+(k+1)) → Bool) (hAB : A*B=signPolynomial v)
    (ha : liftPolynomial a U=A.map (Int.castRingHom (ZMod 4)))
    (hb : liftPolynomial b V=B.map (Int.castRingHom (ZMod 4)))
    (hneq : A*normalizedReciprocal B≠normalizedReciprocal (signPolynomial v))
    (hbudget : 9*companionEvenCount a b≤4*s) (hcap : d+1+2*(r+s)≤ℓ) :
    (∃ w : WindowPrescription (d+(k+1)), (windowExceptionSet w).card≤s ∧
      (Nonempty (CompatibleProducts a U b V (d+(k+1)) (windowExceptionSet w)
        (windowResidue w 0) (windowResidue w 1) (windowResidue w 2) (windowResidue w 3)) ∧
      r≤smallTargetActiveCount (endLift a U false) (endLift a U true) b V
        (windowExceptionSet w) (smallSchedule k (k/2) (le_refl _)))) ∨
    HasSparseLargeDivisor (d+(k+1)) ℓ (signPolynomial v) := by
  obtain ⟨T,ρ,hT,hcard,hp⟩ := integral_factor_prescription_data a U b V A B hA hB hd he ha hb v hAB
  have hTs : T.card≤s := by omega
  by_cases hactive : r≤smallTargetActiveCount (endLift a U false) (endLift a U true)
      b V T (smallSchedule k (k/2) (le_refl _))
  · left
    let w := encodeWindowPrescription (d+(k+1)) T ρ
    have hw : windowExceptionSet w=T := encodeWindowPrescription_set (d+(k+1)) T hT ρ
    have hρ (i : Fin 4) : windowResidue w i=extendFinitePrescription T (ρ i) :=
      encodeWindowPrescription_residue (d+(k+1)) T hT ρ i
    have hP0 : (signPolynomial v).coeff 0=1 ∨ (signPolynomial v).coeff 0= -1 :=
      (signPolynomial_spec v).2.1 0 (by omega)
    obtain ⟨hA0,hB0⟩ := factor_constant_signs (signPolynomial v) A B hP0 hAB
    have hc := integral_factors_compatible a U b V A B hA hB hd he hA0 hB0 ha hb
      (d+(k+1)) T (extendFinitePrescription T (ρ 0)) (extendFinitePrescription T (ρ 1))
      (extendFinitePrescription T (ρ 2)) (extendFinitePrescription T (ρ 3)) hp
    have hex : ∃ w : WindowPrescription (d+(k+1)), (windowExceptionSet w).card≤s ∧
        (Nonempty (CompatibleProducts a U b V (d+(k+1)) (windowExceptionSet w)
          (windowResidue w 0) (windowResidue w 1) (windowResidue w 2) (windowResidue w 3)) ∧
        r≤smallTargetActiveCount (endLift a U false) (endLift a U true) b V
          (windowExceptionSet w) (smallSchedule k (k/2) (le_refl _))) := by
      refine ⟨w,?_,?_,?_⟩
      · rwa [hw]
      · simpa only [hw,hρ] using hc
      · rwa [hw]
    exact hex
  · right
    apply integral_factor_sparse_event d k a U b V A B hA hB hd he horder v hAB ha hb T
      (extendFinitePrescription T (ρ 0)) (extendFinitePrescription T (ρ 1))
      (extendFinitePrescription T (ρ 2)) (extendFinitePrescription T (ρ 3)) hp hneq ℓ
    have hexc := smallSchedule_exception_count k (k/2) (le_refl _) T
    omega

#print axioms integral_small_factor_window_or_sparse
end AiMath.Littlewood
