module

public import AiMath.LittlewoodReduction
public import AiMath.LittlewoodNormalizedLifts

@[expose] public section

namespace AiMath.Littlewood
open Polynomial

/-- Low normalization does not change the fixed reduction when the factor
has odd constant term. No lift bit appears in this conclusion. -/
theorem lowLift_mod_two {d : ℕ} (a u : Fin d → Bool) (hd : 0<d)
    (ha : a ⟨0,hd⟩=true) :
    (lowLift a u).map reduceFour = binaryPolynomial a := by
  have hc : reduceFour ((liftPolynomial a u).coeff 0)=1 := by
    rw [liftPolynomial_coeff_low _ _ _ hd, ha]
    have h := (coefficient_lifts_complete true
      (liftCoefficient true (u ⟨0,hd⟩))).mpr ⟨u ⟨0,hd⟩,rfl⟩
    simpa [bitInt] using h
  rw [lowLift, Polynomial.map_mul, map_C, hc, C_1, one_mul, liftPolynomial_mod_two]

theorem highLift_mod_two {d : ℕ} (a u : Fin d → Bool) :
    (highLift a u).map reduceFour = reflect d (binaryPolynomial a) := by
  rw [highLift, ← reflect_map, liftPolynomial_mod_two]

theorem allOnes_coeff (n i : ℕ) (hi : i≤n) :
    (allOnes n).coeff i=1 := by
  by_cases h : i<n
  · simp [allOnes, ofFn_coeff_eq_val_of_lt _ h, coeff_X_pow, ne_of_lt h]
  · have he : i=n := by omega
    subst i
    simp [allOnes, ofFn_coeff_eq_zero_of_ge _ (le_refl n)]

/-- All low-low product coefficients in range are odd solely from the
fixed binary factorization; no conditioning on actual integral factors. -/
theorem low_product_odd {d e : ℕ} (a u : Fin d → Bool) (b v : Fin e → Bool)
    (hd : 0<d) (he : 0<e) (ha : a ⟨0,hd⟩=true) (hb : b ⟨0,he⟩=true)
    (hab : binaryPolynomial a * binaryPolynomial b=allOnes (d+e))
    (i : ℕ) (hi : i≤d+e) :
    reduceFour ((lowLift a u * lowLift b v).coeff i)=1 := by
  have hp : (lowLift a u * lowLift b v).map reduceFour=allOnes (d+e) := by
    rw [Polynomial.map_mul, lowLift_mod_two a u hd ha, lowLift_mod_two b v he hb, hab]
  have h := congrArg (fun p : (ZMod 2)[X] => p.coeff i) hp
  simpa only [coeff_map, allOnes_coeff (d+e) i hi] using h

#print axioms lowLift_mod_two
#print axioms highLift_mod_two
#print axioms low_product_odd
end AiMath.Littlewood
