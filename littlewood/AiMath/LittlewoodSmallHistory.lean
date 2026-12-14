module

public import AiMath.LittlewoodSmallPolynomialTree
public import AiMath.LittlewoodHistoryAdvance

@[expose] public section

namespace AiMath.Littlewood
open Polynomial

noncomputable def smallTargetResidues {e : ℕ} (f g : (ZMod 4)[X])
    (b V : Fin e → Bool) (j : ℕ) : FourResidues :=
  ((f * endLift b V false).coeff j, (g * endLift b V true).coeff j,
   (f * endLift b V true).coeff j, (g * endLift b V false).coeff j)

/-- The factor held fixed can have any degree. Agreement of the exposed
pairs of the other factor suffices to determine the current product. -/
theorem smallProduct_matches_target {e : ℕ} (f : (ZMod 4)[X])
    (b v V : Fin e → Bool) (j : ℕ) (hj : 0<j) (he : 2*j<e)
    (hv : SamePast v V j) (upper : Bool) :
    (f * endLift b (revealWord v j hj he (V ⟨j,by omega⟩,V ⟨e-j,by omega⟩)) upper).coeff j =
      (f * endLift b V upper).coeff j := by
  apply product_prefix
  · intro i _; rfl
  · intro i hi
    exact endLift_same_past b _ V (j+1) (by omega) (by omega)
      (advance_same_past v V j hj he hv) upper i (by omega)

theorem smallRevealedProducts_match_target {e : ℕ} (f g : (ZMod 4)[X])
    (b v V : Fin e → Bool) (j : ℕ) (hj : 0<j) (he : 2*j<e)
    (hv : SamePast v V j) :
    smallRevealedProducts f g b v j hj he (V ⟨j,by omega⟩,V ⟨e-j,by omega⟩) =
      smallTargetResidues f g b V j := by
  apply Prod.ext
  · exact smallProduct_matches_target f b v V j hj he hv false
  · apply Prod.ext
    · exact smallProduct_matches_target g b v V j hj he hv true
    · apply Prod.ext
      · exact smallProduct_matches_target f b v V j hj he hv true
      · exact smallProduct_matches_target g b v V j hj he hv false

theorem prescribed_fixed_product_same_past {e : ℕ} (f : (ZMod 4)[X])
    (b v V : Fin e → Bool) (j : ℕ) (hj : 0<j) (hje : j≤e)
    (hv : SamePast v V j) (upper : Bool) (T : Finset ℕ) (r : ℕ → ZMod 8) :
    ∀ i < j, prescribedCoeff T r (f * endLift b v upper) i =
      prescribedCoeff T r (f * endLift b V upper) i := by
  apply prescribedCoeff_prefix
  intro i hi
  apply product_prefix
  · intro k _; rfl
  · intro k hk
    exact endLift_same_past b v V j hj hje hv upper k (lt_of_le_of_lt hk hi)

theorem smallPrescriptionRhs_same_past {e : ℕ} (f g : (ZMod 4)[X])
    (b v V : Fin e → Bool) (j : ℕ) (hj : 0<j) (hje : j≤e)
    (hv : SamePast v V j) (T : Finset ℕ) (rpl rph rql rqh : ℕ → ZMod 8) :
    smallPrescriptionRhs f g b v j T rpl rph rql rqh =
      smallPrescriptionRhs f g b V j T rpl rph rql rqh := by
  apply prescriptionRhs_prefix
  · exact prescribed_fixed_product_same_past f b v V j hj hje hv false T rpl
  · exact prescribed_fixed_product_same_past g b v V j hj hje hv true T rph
  · exact prescribed_fixed_product_same_past f b v V j hj hje hv true T rql
  · exact prescribed_fixed_product_same_past g b v V j hj hje hv false T rqh

#print axioms smallRevealedProducts_match_target
#print axioms smallPrescriptionRhs_same_past
end AiMath.Littlewood
