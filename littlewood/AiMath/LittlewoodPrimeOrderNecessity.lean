module

public import AiMath.LittlewoodPrimeResidueCriterion
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped BigOperators Classical

/-- Reducing a full sign word modulo two removes every random bit. -/
theorem fullSignPolynomial_mod_two {m : ℕ} (w : Fin m → Bool) :
    (fullSignPolynomial w).map (Int.castRingHom (ZMod 2))=
      ∑ j∈Finset.range m,(X : (ZMod 2)[X])^j := by
  have hs (b : Bool) : (Int.castRingHom (ZMod 2)) (sign b)=1 := by cases b <;> norm_num [sign] <;> decide
  simp only [fullSignPolynomial,ofFn_eq_sum_monomial,Polynomial.map_sum,Polynomial.map_monomial,hs]
  simp only [← C_mul_X_pow_eq_monomial,C_1,one_mul]
  rw [Fin.sum_univ_eq_sum_range]

/-- Divisibility of polynomial geometric periods forces divisibility of
exponents, in characteristic two as well as characteristic zero. -/
theorem nat_dvd_of_X_pow_sub_one_dvd {k m : ℕ} (hk : 0<k)
    (hd : (X^k-1 : (ZMod 2)[X]) ∣ X^m-1) : k ∣ m := by
  apply Nat.dvd_of_mod_eq_zero
  by_contra hn
  have hr : 0<m%k := by omega
  have hi := Polynomial.map_dvd (Int.castRingHom (ZMod 2))
    (X_pow_sub_one_dvd_pow_sub_residue k m)
  simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_one] at hi
  have hsmall : (X^k-1 : (ZMod 2)[X]) ∣ X^(m%k)-1 := by
    have heq : (X^m-1 : (ZMod 2)[X])-(X^m-X^(m%k))=X^(m%k)-1 := by ring
    simpa only [heq] using dvd_sub hd hi
  have he : (X^(m%k)-1 : (ZMod 2)[X])=0 := by
    apply eq_zero_of_dvd_of_degree_lt hsmall
    rw [← C_1,degree_X_pow_sub_C hr,degree_X_pow_sub_C hk]
    exact_mod_cast Nat.mod_lt m hk
  exact (X_pow_sub_C_ne_zero (R:=ZMod 2) hr 1) (by simpa only [C_1] using he)

/-- Necessary arithmetic condition for every prime order. No coprimality
with the characteristic is needed for this implication. -/
theorem prime_order_dvd_coefficient_count {m ell : ℕ} (hp : ell.Prime) (w : Fin m → Bool)
    (hd : cyclotomic ell ℤ ∣ fullSignPolynomial w) : ell ∣ m := by
  letI : Fact ell.Prime := ⟨hp⟩
  have hmap := Polynomial.map_dvd (Int.castRingHom (ZMod 2)) hd
  rw [map_cyclotomic_int,fullSignPolynomial_mod_two] at hmap
  have hmul := mul_dvd_mul hmap (dvd_refl (X-1 : (ZMod 2)[X]))
  rw [cyclotomic_prime_mul_X_sub_one,geom_sum_mul] at hmul
  exact nat_dvd_of_X_pow_sub_one_dvd hp.pos hmul

#print axioms prime_order_dvd_coefficient_count
end AiMath.Littlewood
