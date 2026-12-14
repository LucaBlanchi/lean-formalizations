module

public import AiMath.LittlewoodEndpointSigns
public import OdlyzkoPoonen.Polynomial.ResidueDivisorUniqueness
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

/-- Separation only needs divisibility of the difference, not divisibility
of each individual binary polynomial. This form transfers to sign samples. -/
theorem word_eq_of_difference_residue_divisibility {m q a : ℕ} (hq : 0<q) (ha : a<q)
    {J : ℤ[X]} (hJ : J.Monic)
    (hirr : Irreducible (J.map (Int.castRingHom ℚ)))
    (hsep : ∀ z ∈ (J.map (Int.castRingHom ℂ)).roots,
      ∀ w ∈ (J.map (Int.castRingHom ℂ)).roots, z^q=w^q → z=w)
    (hlarge : Real.sqrt ((m+q+1:ℕ):ℝ)<(J.map (Int.castRingHom ℂ)).mahlerMeasure^q)
    (v w : Fin m → Bool) (hdiv : J ∣ wordPolynomial v-wordPolynomial w)
    (hfixed : ∀ i : Fin m, (i.val+1)%q≠a → v i=w i) : v=w := by
  by_contra hne
  let R := contract q (X^(q-a)*(wordPolynomial v-wordPolynomial w))
  have he : expand ℤ q R=X^(q-a)*(wordPolynomial v-wordPolynomial w) :=
    residue_word_difference_expand hq ha v w hfixed
  have hR : R≠0 := by
    intro hz
    rw [hz,map_zero] at he
    have hd : wordPolynomial v-wordPolynomial w=0 :=
      (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ X_ne_zero)
    exact hne (wordPolynomial_injective (sub_eq_zero.mp hd))
  have hd : J ∣ expand ℤ q R := by rw [he]; exact dvd_mul_of_dvd_right hdiv _
  have hm : J.map (Int.castRingHom ℂ) ∣ expand ℂ q (R.map (Int.castRingHom ℂ)) := by
    simpa only [map_expand] using Polynomial.map_dvd (Int.castRingHom ℂ) hd
  have hlow := mahlerMeasure_pow_le_of_dvd_expand q (hJ.map _)
    (one_le_norm_leadingCoeff_int_map hR) (complex_roots_nodup_of_rational_irreducible hirr) hsep hm
  have hupp := mahlerMeasure_contract_shifted_word_difference_le hq (Nat.sub_le q a) v w
  exact (not_lt_of_ge (hlow.trans hupp)) hlarge

/-- Scalar cancellation for monic integer divisors, proved through Gauss's
lemma over Q. The scalar is nonzero but need not be an integer unit. -/
theorem monic_dvd_of_C_mul {J D : ℤ[X]} (hJ : J.Monic) (c : ℤ) (hc : c≠0)
    (h : J ∣ C c*D) : J ∣ D := by
  apply (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast J D hJ.isPrimitive).mpr
  have hm := Polynomial.map_dvd (Int.castRingHom ℚ) h
  rw [Polynomial.map_mul,Polynomial.map_C] at hm
  have hcast : (Int.castRingHom ℚ) c≠0 := by
    change (c:ℚ)≠0
    exact_mod_cast hc
  exact (Polynomial.dvd_C_mul hcast).mp hm

/-- Two sign samples with the same fixed constant coefficient cannot both
be divisible by a determining factor if they differ only in one residue
class. The factor two from sign differences is explicitly cancelled. -/
theorem endpoint_sign_eq_of_residue_divisibility {m q a : ℕ} (hq : 0<q) (ha : a<q)
    {J : ℤ[X]} (hJ : J.Monic)
    (hirr : Irreducible (J.map (Int.castRingHom ℚ)))
    (hsep : ∀ z ∈ (J.map (Int.castRingHom ℂ)).roots,
      ∀ w ∈ (J.map (Int.castRingHom ℂ)).roots, z^q=w^q → z=w)
    (hlarge : Real.sqrt ((m+q+1:ℕ):ℝ)<(J.map (Int.castRingHom ℂ)).mahlerMeasure^q)
    (s : Bool) (v w : Fin m → Bool)
    (hv : J ∣ endpointSignPolynomial s v) (hw : J ∣ endpointSignPolynomial s w)
    (hfixed : ∀ i : Fin m, (i.val+1)%q≠a → v i=w i) : v=w := by
  have hscaled : J ∣ C (-2)*(wordPolynomial v-wordPolynomial w) := by
    rw [← endpointSignPolynomial_difference s v w]
    exact dvd_sub hv hw
  have hdiv := monic_dvd_of_C_mul hJ (-2) (by norm_num) hscaled
  exact word_eq_of_difference_residue_divisibility hq ha hJ hirr hsep hlarge v w hdiv hfixed

#print axioms endpoint_sign_eq_of_residue_divisibility
end AiMath.Littlewood
