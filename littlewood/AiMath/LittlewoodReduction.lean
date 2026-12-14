module

public import AiMath.LittlewoodLifts
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
noncomputable def binaryPolynomial {d : ℕ} (a : Fin d → Bool) : (ZMod 2)[X] :=
  ofFn d (fun i => (bitInt (a i) : ZMod 2)) + X^d

noncomputable def allOnes (n : ℕ) : (ZMod 2)[X] :=
  ofFn n (fun _ => 1) + X^n

theorem signPolynomial_mod_two {n : ℕ} (v : Fin n → Bool) :
    (signPolynomial v).map (Int.castRingHom (ZMod 2)) = allOnes n := by
  ext i
  rw [coeff_map]
  by_cases hi : i < n
  · rw [signPolynomial_coeff_low _ _ hi]
    simp only [allOnes, coeff_add, ofFn_coeff_eq_val_of_lt _ hi,
      coeff_X_pow, ne_of_lt hi]
    cases v ⟨i,hi⟩ <;> norm_num [sign]
    all_goals decide
  · rw [signPolynomial_coeff_high _ _ (by omega)]
    simp [allOnes, ofFn_coeff_eq_zero_of_ge _ (show n ≤ i by omega), coeff_X_pow, eq_comm]

/-- The reduction of a lift is independent of every lift bit. -/
theorem liftPolynomial_mod_two {d : ℕ} (a u : Fin d → Bool) :
    (liftPolynomial a u).map reduceFour = binaryPolynomial a := by
  ext i
  rw [coeff_map]
  by_cases hi : i < d
  · rw [liftPolynomial_coeff_low _ _ _ hi]
    have hc := (coefficient_lifts_complete (a ⟨i,hi⟩)
      (liftCoefficient (a ⟨i,hi⟩) (u ⟨i,hi⟩))).mpr ⟨u ⟨i,hi⟩, rfl⟩
    simp [binaryPolynomial, ofFn_coeff_eq_val_of_lt _ hi, coeff_X_pow, ne_of_lt hi, hc]
  · rw [liftPolynomial_coeff_high _ _ _ (by omega)]
    by_cases hn : i = d
    · subst i
      simp [binaryPolynomial, ofFn_coeff_eq_zero_of_ge _ (le_refl d), coeff_X_pow]
    · simp [hn, binaryPolynomial, ofFn_coeff_eq_zero_of_ge _ (show d ≤ i by omega),
        coeff_X_pow]

/-- Thus every pair of lifts, including pairs without an integral
factorization above them, has the deterministic product reduction J. -/
theorem every_lift_pair_reduces_to_J {d e : ℕ}
    (a u : Fin d → Bool) (b v : Fin e → Bool)
    (hab : binaryPolynomial a * binaryPolynomial b = allOnes (d+e)) :
    ((liftPolynomial a u)*(liftPolynomial b v)).map reduceFour=allOnes (d+e) := by
  rw [Polynomial.map_mul, liftPolynomial_mod_two, liftPolynomial_mod_two, hab]

#print axioms liftPolynomial_mod_two
#print axioms every_lift_pair_reduces_to_J

/-- Coefficientwise reduction of every monic integral factor is the fixed
binary factor encoded by its reduction word. -/
theorem integral_reduction_eq_binary {d : ℕ} (a : Fin d → Bool) (A : ℤ[X])
    (hm : A.Monic) (hd : A.natDegree=d)
    (hr : ∀ i : Fin d, (A.coeff i.val : ZMod 2) =
      (bitInt (a i) : ZMod 2)) :
    A.map (Int.castRingHom (ZMod 2)) = binaryPolynomial a := by
  ext i
  rw [coeff_map]
  by_cases hi : i < d
  · simp [binaryPolynomial, ofFn_coeff_eq_val_of_lt _ hi, coeff_X_pow,
      ne_of_lt hi, hr ⟨i,hi⟩]
  · by_cases he : i = d
    · subst i
      have ht : A.coeff d=1 := by rw [← hd]; exact hm
      simp [ht, binaryPolynomial, ofFn_coeff_eq_zero_of_ge _ (le_refl d), coeff_X_pow]
    · have hzero : A.coeff i=0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hzero, binaryPolynomial, ofFn_coeff_eq_zero_of_ge _ (show d ≤ i by omega),
        coeff_X_pow, he]

/-- Every actual factorization has reductions belonging to the deterministic
factorization J=a b over F₂, as required before the union over a,b. -/
theorem actual_reductions_factor_J {d e : ℕ} (a : Fin d → Bool) (b : Fin e → Bool)
    (A B : ℤ[X]) (hA : A.Monic) (hB : B.Monic)
    (hd : A.natDegree=d) (he : B.natDegree=e)
    (ha : ∀ i : Fin d, (A.coeff i.val : ZMod 2) =
      (bitInt (a i) : ZMod 2))
    (hb : ∀ i : Fin e, (B.coeff i.val : ZMod 2) =
      (bitInt (b i) : ZMod 2))
    (v : Fin (d+e) → Bool) (hp : A*B=signPolynomial v) :
    binaryPolynomial a * binaryPolynomial b = allOnes (d+e) := by
  rw [← integral_reduction_eq_binary a A hA hd ha,
    ← integral_reduction_eq_binary b B hB he hb, ← Polynomial.map_mul, hp]
  exact signPolynomial_mod_two v

#print axioms signPolynomial_mod_two
#print axioms actual_reductions_factor_J
end AiMath.Littlewood
