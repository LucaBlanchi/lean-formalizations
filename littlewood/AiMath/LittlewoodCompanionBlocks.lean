module

public import AiMath.LittlewoodModFourBits
public import AiMath.LittlewoodReduction
public import Mathlib.Algebra.Polynomial.Reverse

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped Classical

local instance : Fact (1<4) := ⟨by decide⟩

theorem liftPolynomial_monic {d : ℕ} (a U : Fin d → Bool) : (liftPolynomial a U).Monic := by
  simpa only [liftPolynomial,add_comm] using
    (monic_X_pow_add (ofFn_degree_lt (fun i : Fin d => liftCoefficient (a i) (U i))))

theorem liftPolynomial_natDegree {d : ℕ} (a U : Fin d → Bool) :
    (liftPolynomial a U).natDegree=d := by
  unfold liftPolynomial
  rw [natDegree_add_eq_right_of_degree_lt]
  · simp
  · simpa only [degree_X_pow] using
      (ofFn_degree_lt (fun i : Fin d => liftCoefficient (a i) (U i)))

theorem reflected_lift_coeff_zero {e : ℕ} (b V : Fin e → Bool) :
    (reflect e (liftPolynomial b V)).coeff 0=1 := by
  rw [coeff_reflect,revAt_le (Nat.zero_le e),Nat.sub_zero,
    liftPolynomial_coeff_high b V e (le_refl e)]
  simp

/-- The raw companion differs from the normalized integer companion only by
an endpoint sign. Ambient reflection agrees with reverse for these lifts. -/
noncomputable def rawLiftCompanion {d e : ℕ} (a U : Fin d → Bool) (b V : Fin e → Bool) :
    (ZMod 4)[X] := liftPolynomial a U * reflect e (liftPolynomial b V)

noncomputable def rawCompanionParity {d e : ℕ} (a : Fin d → Bool) (b : Fin e → Bool) :
    (ZMod 2)[X] := binaryPolynomial a * reflect e (binaryPolynomial b)

theorem rawLiftCompanion_eq_reverse {d e : ℕ} (a U : Fin d → Bool) (b V : Fin e → Bool) :
    rawLiftCompanion a U b V=liftPolynomial a U*(liftPolynomial b V).reverse := by
  rw [reverse,liftPolynomial_natDegree]
  rfl

theorem rawLiftCompanion_mod_two {d e : ℕ} (a U : Fin d → Bool) (b V : Fin e → Bool) :
    (rawLiftCompanion a U b V).map reduceFour=rawCompanionParity a b := by
  rw [rawLiftCompanion,Polynomial.map_mul,← reflect_map,liftPolynomial_mod_two,liftPolynomial_mod_two]
  rfl

theorem rawLiftCompanion_coeff_reduction {d e : ℕ}
    (a U : Fin d → Bool) (b V : Fin e → Bool) (j : ℕ) :
    reduceFour ((rawLiftCompanion a U b V).coeff j)=(rawCompanionParity a b).coeff j := by
  have h := congrArg (fun p : (ZMod 2)[X] => p.coeff j) (rawLiftCompanion_mod_two a U b V)
  simpa only [coeff_map] using h

/-- The first block comprises actual coefficients at positions 1,...,e. -/
noncomputable def lowCompanionBits {d e : ℕ} (a U : Fin d → Bool) (b V : Fin e → Bool) :
    Fin e → Bool := fun i => upperBitFour ((rawLiftCompanion a U b V).coeff (i.val+1))

/-- The second full block is the first block after reversing the product and
exchanging the factors. It covers positions d+e-1,...,e of the original product. -/
noncomputable def highCompanionBits {d e : ℕ} (a U : Fin d → Bool) (b V : Fin e → Bool) :
    Fin d → Bool := lowCompanionBits b V a U

theorem reflect_rawLiftCompanion {d e : ℕ} (a U : Fin d → Bool) (b V : Fin e → Bool) :
    reflect (d+e) (rawLiftCompanion a U b V)=rawLiftCompanion b V a U := by
  have hr : (reflect e (liftPolynomial b V)).natDegree ≤ e :=
    natDegree_reflect_le.trans (by rw [liftPolynomial_natDegree,max_self])
  rw [rawLiftCompanion,reflect_mul _ _ (liftPolynomial_natDegree a U).le hr,reflect_reflect]
  unfold rawLiftCompanion
  ring

theorem highCompanionBits_actual_coefficient {d e : ℕ}
    (a U : Fin d → Bool) (b V : Fin e → Bool) (i : Fin d) :
    highCompanionBits a U b V i=
      upperBitFour ((rawLiftCompanion a U b V).coeff (d+e-(i.val+1))) := by
  unfold highCompanionBits lowCompanionBits
  rw [← reflect_rawLiftCompanion a U b V,coeff_reflect,revAt_le (by have := i.isLt; omega)]

/-- Endpoint parity one is forced by every nontrivial binary factorization
of J. It is not a restriction to a specially chosen factor subfamily. -/
theorem binary_factor_constants_true {d e : ℕ} (a : Fin d → Bool) (b : Fin e → Bool)
    (hd : 0<d) (he : 0<e) (hab : binaryPolynomial a*binaryPolynomial b=allOnes (d+e)) :
    a ⟨0,hd⟩=true ∧ b ⟨0,he⟩=true := by
  have h0 := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) hab
  have hsum : 0<d+e := by omega
  simp only [mul_coeff_zero,binaryPolynomial,coeff_add,ofFn_coeff_eq_val_of_lt _ hd,
    ofFn_coeff_eq_val_of_lt _ he,coeff_X_pow,ne_of_lt hd,ne_of_lt he,ite_false,add_zero] at h0
  have hJ : (allOnes (d+e)).coeff 0=1 := by
    simp [allOnes,ofFn_coeff_eq_val_of_lt _ hsum,coeff_X_pow,ne_of_lt hsum]
  rw [hJ] at h0
  have hbit : ∀ x y : Bool, (bitInt x:ZMod 2)*(bitInt y:ZMod 2)=1 → x=true ∧ y=true := by decide
  exact hbit _ _ h0

#print axioms reflect_rawLiftCompanion
#print axioms binary_factor_constants_true
end AiMath.Littlewood
