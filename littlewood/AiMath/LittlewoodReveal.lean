module

public import AiMath.LittlewoodNormalizedLifts
public import AiMath.LittlewoodResidueTests

@[expose] public section

namespace AiMath.Littlewood
open Polynomial

/-- Assign the two fresh internal coefficients at opposite ends. -/
def revealWord {d : ℕ} (u : Fin d → Bool) (j : ℕ)
    (hj : 0 < j) (hmid : 2*j < d) (x : Bool × Bool) : Fin d → Bool :=
  Function.update (Function.update u ⟨j,by omega⟩ x.1) ⟨d-j,by omega⟩ x.2

theorem revealWord_low {d : ℕ} (u : Fin d → Bool) (j : ℕ)
    (hj : 0 < j) (hmid : 2*j < d) (x : Bool × Bool) :
    revealWord u j hj hmid x ⟨j,by omega⟩ = x.1 := by
  have hn : (⟨j,by omega⟩ : Fin d) ≠ ⟨d-j,by omega⟩ := by
    intro h
    have hv : j=d-j := congrArg Fin.val h
    omega
  simp [revealWord, Function.update_of_ne hn]

theorem revealWord_high {d : ℕ} (u : Fin d → Bool) (j : ℕ)
    (hj : 0 < j) (hmid : 2*j < d) (x : Bool × Bool) :
    revealWord u j hj hmid x ⟨d-j,by omega⟩ = x.2 := by
  simp [revealWord]

/-- Every previously revealed coefficient, including the constant, is fixed. -/
theorem revealWord_prefix {d : ℕ} (u : Fin d → Bool) (j : ℕ)
    (hj : 0 < j) (hmid : 2*j < d) (x : Bool × Bool) (i : Fin d)
    (hi : i.val < j ∨ d-j < i.val) : revealWord u j hj hmid x i = u i := by
  have hlo : i ≠ ⟨j,by omega⟩ := by
    intro h
    have hv : i.val=j := congrArg Fin.val h
    omega
  have hhi : i ≠ ⟨d-j,by omega⟩ := by
    intro h
    have hv : i.val=d-j := congrArg Fin.val h
    omega
  simp [revealWord, Function.update_of_ne hlo, Function.update_of_ne hhi]

theorem lowLift_reveal_prefix {d : ℕ} (a u : Fin d → Bool) (j : ℕ)
    (hj : 0 < j) (hmid : 2*j < d) (x : Bool × Bool) (k : ℕ) (hk : k < j) :
    (lowLift a (revealWord u j hj hmid x)).coeff k = (lowLift a u).coeff k := by
  simp only [lowLift, coeff_C_mul,
    liftPolynomial_coeff_low _ _ _ (show 0 < d by omega),
    liftPolynomial_coeff_low _ _ _ (show k < d by omega)]
  rw [revealWord_prefix u j hj hmid x _ (Or.inl hj),
    revealWord_prefix u j hj hmid x _ (Or.inl hk)]

theorem highLift_reveal_prefix {d : ℕ} (a u : Fin d → Bool) (j : ℕ)
    (hj : 0 < j) (hmid : 2*j < d) (x : Bool × Bool) (k : ℕ) (hk : k < j) :
    (highLift a (revealWord u j hj hmid x)).coeff k = (highLift a u).coeff k := by
  by_cases hk0 : k=0
  · subst k
    rw [highLift_constant, highLift_constant]
  · rw [highLift_coeff _ _ (by omega), highLift_coeff _ _ (by omega),
      liftPolynomial_coeff_low _ _ _ (show d-k < d by omega),
      liftPolynomial_coeff_low _ _ _ (show d-k < d by omega)]
    have hidx : d-j < d-k := by omega
    rw [revealWord_prefix u j hj hmid x ⟨d-k,by omega⟩ (Or.inr hidx)]

/-- The two new bits affect the low and high normalized coefficients in
separate coordinates, with coefficient two modulo four. -/
theorem lowLift_reveal_affine {d : ℕ} (a u : Fin d → Bool) (j : ℕ)
    (hj : 0 < j) (hmid : 2*j < d) (ha : a ⟨0,by omega⟩=true) (x : Bool × Bool) :
    (lowLift a (revealWord u j hj hmid x)).coeff j =
      (lowLift a (revealWord u j hj hmid (false,false))).coeff j +
        2*(bitInt x.1 : ZMod 4) := by
  simp only [lowLift, coeff_C_mul,
    liftPolynomial_coeff_low _ _ _ (show 0 < d by omega),
    liftPolynomial_coeff_low _ _ _ (show j < d by omega)]
  rw [revealWord_prefix u j hj hmid x _ (Or.inl hj),
    revealWord_prefix u j hj hmid (false,false) _ (Or.inl hj),
    revealWord_low, revealWord_low, ha]
  exact normalized_coefficient_affine _ _ _

theorem highLift_reveal_affine {d : ℕ} (a u : Fin d → Bool) (j : ℕ)
    (hj : 0 < j) (hmid : 2*j < d) (x : Bool × Bool) :
    (highLift a (revealWord u j hj hmid x)).coeff j =
      (highLift a (revealWord u j hj hmid (false,false))).coeff j +
        2*(bitInt x.2 : ZMod 4) := by
  rw [highLift_coeff _ _ (by omega), highLift_coeff _ _ (by omega),
    liftPolynomial_coeff_low _ _ _ (show d-j < d by omega),
    liftPolynomial_coeff_low _ _ _ (show d-j < d by omega),
    revealWord_high, revealWord_high]
  exact coefficient_affine _ _

#print axioms lowLift_reveal_prefix
#print axioms highLift_reveal_prefix
#print axioms lowLift_reveal_affine
#print axioms highLift_reveal_affine
end AiMath.Littlewood
