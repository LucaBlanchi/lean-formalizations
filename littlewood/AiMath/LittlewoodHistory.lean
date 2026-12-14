module

public import AiMath.LittlewoodProductReveal
public import AiMath.LittlewoodPrescriptions

@[expose] public section

namespace AiMath.Littlewood
open Polynomial

/-- The factor coefficients revealed strictly before step j. Unknown middle
bits may differ arbitrarily between two histories. -/
def SamePast {d : ℕ} (u v : Fin d → Bool) (j : ℕ) : Prop :=
  ∀ i : Fin d, i.val < j ∨ d-j < i.val → u i=v i

theorem lowLift_same_past {d : ℕ} (a u v : Fin d → Bool) (j : ℕ)
    (hj : 0 < j) (hjd : j ≤ d) (h : SamePast u v j) :
    ∀ k < j, (lowLift a u).coeff k=(lowLift a v).coeff k := by
  intro k hk
  simp only [lowLift, coeff_C_mul,
    liftPolynomial_coeff_low _ _ _ (show 0 < d by omega),
    liftPolynomial_coeff_low _ _ _ (show k < d by omega)]
  rw [h ⟨0,by omega⟩ (Or.inl hj), h ⟨k,by omega⟩ (Or.inl hk)]

theorem highLift_same_past {d : ℕ} (a u v : Fin d → Bool) (j : ℕ)
    (hjd : j ≤ d) (h : SamePast u v j) :
    ∀ k < j, (highLift a u).coeff k=(highLift a v).coeff k := by
  intro k hk
  by_cases hk0 : k=0
  · subst k
    rw [highLift_constant, highLift_constant]
  · rw [highLift_coeff _ _ (by omega), highLift_coeff _ _ (by omega),
      liftPolynomial_coeff_low _ _ _ (show d-k < d by omega),
      liftPolynomial_coeff_low _ _ _ (show d-k < d by omega)]
    have hidx : d-j < d-k := by omega
    rw [h ⟨d-k,by omega⟩ (Or.inr hidx)]

theorem endLift_same_past {d : ℕ} (a u v : Fin d → Bool) (j : ℕ)
    (hj : 0 < j) (hjd : j ≤ d) (h : SamePast u v j) (upper : Bool) :
    ∀ k < j, (endLift a u upper).coeff k=(endLift a v upper).coeff k := by
  cases upper
  · exact lowLift_same_past a u v j hj hjd h
  · exact highLift_same_past a u v j hjd h

/-- All four products have the same decoded prefixes for a fixed
prescription and the same past. In particular their right sides K_j are fixed
before revealing the next pair, regardless of every unused future bit. -/
theorem prescribed_product_same_past {d e : ℕ}
    (a u u' : Fin d → Bool) (b v v' : Fin e → Bool) (j : ℕ)
    (hj : 0 < j) (hjd : j ≤ d) (hje : j ≤ e)
    (hu : SamePast u u' j) (hv : SamePast v v' j)
    (sa sb : Bool) (T : Finset ℕ) (r : ℕ → ZMod 8) :
    ∀ k < j,
      prescribedCoeff T r ((endLift a u sa)*(endLift b v sb)) k =
        prescribedCoeff T r ((endLift a u' sa)*(endLift b v' sb)) k := by
  apply prescribedCoeff_prefix
  intro k hk
  apply product_prefix
  · intro i hi
    exact endLift_same_past a u u' j hj hjd hu sa i (lt_of_le_of_lt hi hk)
  · intro i hi
    exact endLift_same_past b v v' j hj hje hv sb i (lt_of_le_of_lt hi hk)

/-- The actual next-test target is measurable from the past. Four separate
exceptional prescriptions are allowed, and future lift bits remain arbitrary. -/
noncomputable def polynomialPrescriptionRhs {d e : ℕ}
    (a u : Fin d → Bool) (b v : Fin e → Bool) (j : ℕ)
    (T : Finset ℕ) (rpl rph rql rqh : ℕ → ZMod 8) : ZMod 8 :=
  prescriptionRhs j
    (prescribedCoeff T rpl (endLift a u false * endLift b v false))
    (prescribedCoeff T rph (endLift a u true * endLift b v true))
    (prescribedCoeff T rql (endLift a u false * endLift b v true))
    (prescribedCoeff T rqh (endLift a u true * endLift b v false))

theorem polynomialPrescriptionRhs_same_past {d e : ℕ}
    (a u u' : Fin d → Bool) (b v v' : Fin e → Bool) (j : ℕ)
    (hj : 0<j) (hjd : j≤d) (hje : j≤e)
    (hu : SamePast u u' j) (hv : SamePast v v' j)
    (T : Finset ℕ) (rpl rph rql rqh : ℕ → ZMod 8) :
    polynomialPrescriptionRhs a u b v j T rpl rph rql rqh =
      polynomialPrescriptionRhs a u' b v' j T rpl rph rql rqh := by
  apply prescriptionRhs_prefix
  · exact prescribed_product_same_past a u u' b v v' j hj hjd hje hu hv false false T rpl
  · exact prescribed_product_same_past a u u' b v v' j hj hjd hje hu hv true true T rph
  · exact prescribed_product_same_past a u u' b v v' j hj hjd hje hu hv false true T rql
  · exact prescribed_product_same_past a u u' b v v' j hj hjd hje hu hv true false T rqh

#print axioms polynomialPrescriptionRhs_same_past
#print axioms prescribed_product_same_past
end AiMath.Littlewood
