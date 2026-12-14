module

public import AiMath.LittlewoodDivisorCode
public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped Classical

/-- Normalize an integer divisor of a monic polynomial to a monic polynomial.
No Bezout property of Z[X] is used. -/
theorem monic_normalize_of_dvd_monic {P D : ℤ[X]} (hP : P.Monic) (hD : D ∣ P) :
    (normalize D).Monic := by
  rw [Monic,leadingCoeff_normalize]
  exact normalize_eq_one.mpr (hP.isUnit_leadingCoeff_of_dvd hD)

/-- The two cofactors after removing the common factor are relatively prime
in the divisibility sense. This does not assert an integral Bezout identity. -/
theorem monic_common_factor_relPrime {P Q : ℤ[X]} (hP : P.Monic) (hQ : Q.Monic) :
    ∃ A B C : ℤ[X], A.Monic ∧ B.Monic ∧ C.Monic ∧
      P=A*B ∧ Q=A*C ∧ IsRelPrime B C := by
  obtain ⟨B,C,hB,hC,hcop⟩ := extract_gcd P Q
  let G := GCDMonoid.gcd P Q
  have hGB : normalize G*normalize B=P := by
    rw [← normalize_mul,← hB,hP.normalize_eq_self]
  have hGC : normalize G*normalize C=Q := by
    rw [← normalize_mul,← hC,hQ.normalize_eq_self]
  have hg : (normalize G).Monic :=
    monic_normalize_of_dvd_monic hP (gcd_dvd_left P Q)
  have hb : (normalize B).Monic := hg.of_mul_monic_left (hGB.symm ▸ hP)
  have hc : (normalize C).Monic := hg.of_mul_monic_left (hGC.symm ▸ hQ)
  have hrel : IsRelPrime B C := gcd_isUnit_iff_isRelPrime.mp hcop
  have hrel' := (associated_normalize B).isRelPrime_left hrel
  have hrel'' := (associated_normalize C).isRelPrime_right hrel'
  exact ⟨normalize G,normalize B,normalize C,hg,hb,hc,hGB.symm,hGC.symm,hrel''⟩

#print axioms monic_common_factor_relPrime
end AiMath.Littlewood
