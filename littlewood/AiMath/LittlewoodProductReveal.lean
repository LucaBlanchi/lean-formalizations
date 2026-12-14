module

public import AiMath.LittlewoodReveal
public import AiMath.LittlewoodCoefficients

@[expose] public section

namespace AiMath.Littlewood
open Polynomial

/-- The normalized factor viewed from its low or high end. -/
noncomputable def endLift {d : ℕ} (a u : Fin d → Bool) (upper : Bool) : (ZMod 4)[X] :=
  if upper then highLift a u else lowLift a u

def endBit (upper : Bool) (x : Bool × Bool) : Bool := if upper then x.2 else x.1

lemma endLift_constant {d : ℕ} (a u : Fin d → Bool) (hd : 0 < d)
    (ha : a ⟨0,hd⟩=true) (upper : Bool) : (endLift a u upper).coeff 0=1 := by
  cases upper
  · exact lowLift_constant a u hd ha
  · exact highLift_constant a u

lemma endLift_reveal_prefix {d : ℕ} (a u : Fin d → Bool) (j : ℕ)
    (hj : 0 < j) (hmid : 2*j < d) (x : Bool × Bool) (upper : Bool)
    (k : ℕ) (hk : k < j) :
    (endLift a (revealWord u j hj hmid x) upper).coeff k = (endLift a u upper).coeff k := by
  cases upper
  · exact lowLift_reveal_prefix a u j hj hmid x k hk
  · exact highLift_reveal_prefix a u j hj hmid x k hk

lemma endLift_reveal_affine {d : ℕ} (a u : Fin d → Bool) (j : ℕ)
    (hj : 0 < j) (hmid : 2*j < d) (ha : a ⟨0,by omega⟩=true)
    (x : Bool × Bool) (upper : Bool) :
    (endLift a (revealWord u j hj hmid x) upper).coeff j =
      (endLift a (revealWord u j hj hmid (false,false)) upper).coeff j +
        2*(bitInt (endBit upper x) : ZMod 4) := by
  cases upper
  · exact lowLift_reveal_affine a u j hj hmid ha x
  · exact highLift_reveal_affine a u j hj hmid x

/-- Product coefficients strictly before the reveal index do not depend on
any of the four fresh bits, at either choice of ends. -/
theorem revealed_product_prefix {d e : ℕ} (a u : Fin d → Bool) (b v : Fin e → Bool)
    (j : ℕ) (hj : 0 < j) (hd : 2*j < d) (he : 2*j < e)
    (x y : Bool × Bool) (sa sb : Bool) (k : ℕ) (hk : k < j) :
    ((endLift a (revealWord u j hj hd x) sa)*
      (endLift b (revealWord v j hj he y) sb)).coeff k =
      ((endLift a u sa)*(endLift b v sb)).coeff k := by
  apply product_prefix
  · intro i hi
    exact endLift_reveal_prefix a u j hj hd x sa i (lt_of_le_of_lt hi hk)
  · intro i hi
    exact endLift_reveal_prefix b v j hj he y sb i (lt_of_le_of_lt hi hk)

/-- This covers all four products P_L, P_H, Q_L and Q_H. The two selected
fresh bits enter linearly, and the remaining shift is the all-zero reveal. -/
theorem revealed_product_affine {d e : ℕ} (a u : Fin d → Bool) (b v : Fin e → Bool)
    (j : ℕ) (hj : 0 < j) (hd : 2*j < d) (he : 2*j < e)
    (ha : a ⟨0,by omega⟩=true) (hb : b ⟨0,by omega⟩=true)
    (x y : Bool × Bool) (sa sb : Bool) :
    ((endLift a (revealWord u j hj hd x) sa)*
      (endLift b (revealWord v j hj he y) sb)).coeff j =
    ((endLift a (revealWord u j hj hd (false,false)) sa)*
      (endLift b (revealWord v j hj he (false,false)) sb)).coeff j +
      2*((bitInt (endBit sa x) : ZMod 4)+(bitInt (endBit sb y) : ZMod 4)) := by
  have hac (z : Bool × Bool) :
      (endLift a (revealWord u j hj hd z) sa).coeff 0=1 := by
    apply endLift_constant _ _ (by omega) _ sa
    exact ha
  have hbc (z : Bool × Bool) :
      (endLift b (revealWord v j hj he z) sb).coeff 0=1 := by
    apply endLift_constant _ _ (by omega) _ sb
    exact hb
  have hpa : ∀ i < j,
      (endLift a (revealWord u j hj hd (false,false)) sa).coeff i =
        (endLift a (revealWord u j hj hd x) sa).coeff i := by
    intro i hi
    rw [endLift_reveal_prefix _ _ _ _ _ _ _ _ hi,
      endLift_reveal_prefix _ _ _ _ _ _ _ _ hi]
  have hpb : ∀ i < j,
      (endLift b (revealWord v j hj he (false,false)) sb).coeff i =
        (endLift b (revealWord v j hj he y) sb).coeff i := by
    intro i hi
    rw [endLift_reveal_prefix _ _ _ _ _ _ _ _ hi,
      endLift_reveal_prefix _ _ _ _ _ _ _ _ hi]
  have hh := product_fresh_increment
    (endLift a (revealWord u j hj hd (false,false)) sa)
    (endLift b (revealWord v j hj he (false,false)) sb)
    (endLift a (revealWord u j hj hd x) sa)
    (endLift b (revealWord v j hj he y) sb)
    hj (hac _) (hbc _) (hac _) (hbc _) hpa hpb
  rw [endLift_reveal_affine a u j hj hd ha x sa,
    endLift_reveal_affine b v j hj he hb y sb] at hh
  linear_combination hh

/-- The small-factor branch: the other factor is fixed and its degree may
be smaller than j. The new bit in the revealed factor still has coefficient two. -/
theorem fixed_factor_product_affine {e : ℕ} (f : (ZMod 4)[X]) (hf : f.coeff 0=1)
    (b v : Fin e → Bool) (j : ℕ) (hj : 0 < j) (he : 2*j < e)
    (hb : b ⟨0,by omega⟩=true) (y : Bool × Bool) (upper : Bool) :
    (f * endLift b (revealWord v j hj he y) upper).coeff j =
      (f * endLift b (revealWord v j hj he (false,false)) upper).coeff j +
        2*(bitInt (endBit upper y) : ZMod 4) := by
  have hbc (z : Bool × Bool) :
      (endLift b (revealWord v j hj he z) upper).coeff 0=1 :=
    endLift_constant _ _ (by omega) hb upper
  have hpb : ∀ i < j,
      (endLift b (revealWord v j hj he (false,false)) upper).coeff i =
        (endLift b (revealWord v j hj he y) upper).coeff i := by
    intro i hi
    rw [endLift_reveal_prefix _ _ _ _ _ _ _ _ hi,
      endLift_reveal_prefix _ _ _ _ _ _ _ _ hi]
  have hh := product_fresh_increment f
    (endLift b (revealWord v j hj he (false,false)) upper) f
    (endLift b (revealWord v j hj he y) upper)
    hj hf (hbc _) hf (hbc _) (fun _ _ => rfl) hpb
  rw [endLift_reveal_affine b v j hj he hb y upper] at hh
  linear_combination hh
#print axioms fixed_factor_product_affine
#print axioms revealed_product_affine
end AiMath.Littlewood
