module

public import AiMath.LittlewoodFourCoefficientCount
public import AiMath.LittlewoodTwicePrimeSymmetry
public import AiMath.LittlewoodPrimeOrderNecessity

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

theorem fullSign_cyclotomic_one_count_dvd {M : ℕ} (w : Fin M → Bool)
    (hd : cyclotomic 1 ℤ∣fullSignPolynomial w) : 2∣M := by
  rw [cyclotomic_one_dvd_iff_eval_one,fullSignPolynomial_eval_one] at hd
  exact ⟨trueBitCount w,by omega⟩

theorem fullSign_twice_prime_count_dvd {M ell : ℕ} (hp : ell.Prime) (hell : Odd ell)
    (w : Fin M → Bool) (hd : cyclotomic (2*ell) ℤ∣fullSignPolynomial w) : ell∣M := by
  rw [← cyclotomic_prime_comp_neg hp hell] at hd
  have h := (dvd_comp_neg_X_iff (cyclotomic ell ℤ) (fullSignPolynomial w)).mpr hd
  rw [fullSignPolynomial_comp_neg] at h
  exact prime_order_dvd_coefficient_count hp (alternatingSignWord w) h

/-- The complete samplewise necessary-condition table in §4. All entries
refer to n+1 coefficients, not polynomial degree n. -/
theorem sign_small_cyclotomic_necessary_conditions {n : ℕ} (w : Fin n → Bool) :
    (cyclotomic 1 ℤ∣signPolynomial w → 2∣n+1) ∧
    (cyclotomic 2 ℤ∣signPolynomial w → 2∣n+1) ∧
    (cyclotomic 4 ℤ∣signPolynomial w → 4∣n+1) ∧
    (cyclotomic 3 ℤ∣signPolynomial w → 3∣n+1) ∧
    (cyclotomic 6 ℤ∣signPolynomial w → 3∣n+1) := by
  let v : Fin (n+1) → Bool := Fin.snoc w false
  have he : fullSignPolynomial v=signPolynomial w := by
    simpa [v,sign] using fullSignPolynomial_normalized false w
  refine ⟨?_,?_,sign_cyclotomic_four_count_dvd w,?_,?_⟩
  · intro hd
    exact fullSign_cyclotomic_one_count_dvd v (he.symm ▸ hd)
  · intro hd
    exact prime_order_dvd_coefficient_count Nat.prime_two v (he.symm ▸ hd)
  · intro hd
    exact prime_order_dvd_coefficient_count (by decide : Nat.Prime 3) v (he.symm ▸ hd)
  · intro hd
    exact fullSign_twice_prime_count_dvd (by decide : Nat.Prime 3) (by decide : Odd 3) v (he.symm ▸ hd)

/-- The displayed exact joint mass when n+1 is divisible by four. -/
theorem signProbability_cyclotomic_four_mass_four_mul {n r : ℕ} (hN : n+1=4*r) :
    signProbability n (fun p => cyclotomic 4 ℤ∣p)=
      ((Nat.choose (2*r) r:ℝ)/(2:ℝ)^(2*r))^2 := by
  rw [signProbability_cyclotomic_four_mass (m:=2*r) (by omega),balancedSignMass,
    if_pos (even_two_mul r)]
  simp

#print axioms sign_small_cyclotomic_necessary_conditions
end AiMath.Littlewood
