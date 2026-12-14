module

public import AiMath.LittlewoodHistory
public import AiMath.LittlewoodLocalTest

@[expose] public section

namespace AiMath.Littlewood
open Polynomial

/-- Assigning the actual next opposite pair extends agreement with a target
word by one step, whatever all still-unrevealed coefficients may be. -/
theorem advance_same_past {d : ℕ} (u U : Fin d → Bool)
    (j : ℕ) (hj : 0<j) (hd : 2*j<d) (hu : SamePast u U j) :
    SamePast (revealWord u j hj hd (U ⟨j,by omega⟩,U ⟨d-j,by omega⟩)) U (j+1) := by
  intro i hi
  by_cases hlo : i.val=j
  · have heq : i=⟨j,by omega⟩ := Fin.ext hlo
    rw [heq]
    exact revealWord_low u j hj hd _
  · by_cases hhi : i.val=d-j
    · have heq : i=⟨d-j,by omega⟩ := Fin.ext hhi
      rw [heq]
      exact revealWord_high u j hj hd _
    · have hp : i.val < j ∨ d-j < i.val := by omega
      rw [revealWord_prefix u j hj hd _ i hp]
      exact hu i hp

/-- When all past pairs agree, assigning the target pair reproduces the
current coefficient of either end of the product. -/
theorem revealedProduct_matches_target {d e : ℕ}
    (a u U : Fin d → Bool) (b v V : Fin e → Bool)
    (j : ℕ) (hj : 0<j) (hd : 2*j<d) (he : 2*j<e)
    (hu : SamePast u U j) (hv : SamePast v V j) (sa sb : Bool) :
    (endLift a (revealWord u j hj hd (U ⟨j,by omega⟩,U ⟨d-j,by omega⟩)) sa *
      endLift b (revealWord v j hj he (V ⟨j,by omega⟩,V ⟨e-j,by omega⟩)) sb).coeff j =
      (endLift a U sa * endLift b V sb).coeff j := by
  apply product_prefix
  · intro i hi
    exact endLift_same_past a _ U (j+1) (by omega) (by omega)
      (advance_same_past u U j hj hd hu) sa i (by omega)
  · intro i hi
    exact endLift_same_past b _ V (j+1) (by omega) (by omega)
      (advance_same_past v V j hj he hv) sb i (by omega)

/-- All four coefficients used by the local test coincide with the target
coefficients after the corresponding actual fresh bits are supplied. -/
theorem revealedProducts_match_target {d e : ℕ}
    (a u U : Fin d → Bool) (b v V : Fin e → Bool)
    (j : ℕ) (hj : 0<j) (hd : 2*j<d) (he : 2*j<e)
    (hu : SamePast u U j) (hv : SamePast v V j) :
    revealedProducts a u b v j hj hd he
      (U ⟨j,by omega⟩,U ⟨d-j,by omega⟩,V ⟨j,by omega⟩,V ⟨e-j,by omega⟩) =
      ((endLift a U false * endLift b V false).coeff j,
       (endLift a U true * endLift b V true).coeff j,
       (endLift a U false * endLift b V true).coeff j,
       (endLift a U true * endLift b V false).coeff j) := by
  apply Prod.ext
  · exact revealedProduct_matches_target a u U b v V j hj hd he hu hv false false
  · apply Prod.ext
    · exact revealedProduct_matches_target a u U b v V j hj hd he hu hv true true
    · apply Prod.ext
      · exact revealedProduct_matches_target a u U b v V j hj hd he hu hv false true
      · exact revealedProduct_matches_target a u U b v V j hj hd he hu hv true false

#print axioms advance_same_past
#print axioms revealedProducts_match_target
end AiMath.Littlewood
