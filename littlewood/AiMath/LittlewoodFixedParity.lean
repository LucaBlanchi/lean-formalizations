module

public import AiMath.LittlewoodNormalizedReduction
public import AiMath.LittlewoodLocalTest

@[expose] public section

namespace AiMath.Littlewood
open Polynomial

noncomputable def binaryEnd {d : ℕ} (a : Fin d → Bool) (upper : Bool) : (ZMod 2)[X] :=
  if upper then reflect d (binaryPolynomial a) else binaryPolynomial a

theorem endLift_mod_two {d : ℕ} (a u : Fin d → Bool) (hd : 0<d)
    (ha : a ⟨0,hd⟩=true) (upper : Bool) :
    (endLift a u upper).map reduceFour=binaryEnd a upper := by
  cases upper
  · exact lowLift_mod_two a u hd ha
  · exact highLift_mod_two a u

noncomputable def fixedProductCoeff {d e : ℕ} (a : Fin d → Bool)
    (b : Fin e → Bool) (j : ℕ) (sa sb : Bool) : ZMod 2 :=
  (binaryEnd a sa * binaryEnd b sb).coeff j

theorem product_parity_fixed {d e : ℕ}
    (a u : Fin d → Bool) (b v : Fin e → Bool)
    (hd : 0<d) (he : 0<e) (ha : a ⟨0,hd⟩=true) (hb : b ⟨0,he⟩=true)
    (j : ℕ) (sa sb : Bool) :
    reduceFour ((endLift a u sa * endLift b v sb).coeff j)=fixedProductCoeff a b j sa sb := by
  have h : (endLift a u sa * endLift b v sb).map reduceFour =
      binaryEnd a sa * binaryEnd b sb := by
    rw [Polynomial.map_mul, endLift_mod_two a u hd ha, endLift_mod_two b v he hb]
  simpa only [coeff_map, fixedProductCoeff] using congrArg (fun p : (ZMod 2)[X] => p.coeff j) h

/-- The selected indices are determined entirely by a,b over F₂, before
any constant, internal, or unused lift bit is sampled. -/
def FixedOdd {d e : ℕ} (a : Fin d → Bool) (b : Fin e → Bool) (j : ℕ) : Prop :=
  fixedProductCoeff a b j false false=1 ∧ fixedProductCoeff a b j true true=1 ∧
  fixedProductCoeff a b j false true=1 ∧ fixedProductCoeff a b j true false=1

theorem revealedProducts_odd_iff {d e : ℕ}
    (a u : Fin d → Bool) (b v : Fin e → Bool)
    (j : ℕ) (hj : 0<j) (hd : 2*j<d) (he : 2*j<e)
    (ha : a ⟨0,by omega⟩=true) (hb : b ⟨0,by omega⟩=true) (x : FourBits) :
    OddResidues (revealedProducts a u b v j hj hd he x) ↔ FixedOdd a b j := by
  dsimp only [OddResidues, revealedProducts, FixedOdd]
  simp only [product_parity_fixed _ _ _ _ (by omega) (by omega) ha hb]

#print axioms product_parity_fixed
#print axioms revealedProducts_odd_iff
end AiMath.Littlewood
