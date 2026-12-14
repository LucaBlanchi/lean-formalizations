module

public import AiMath.LittlewoodGcdImageProjections

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped Classical

/-- The nonzero constant coefficient needed for the prefix argument
follows from divisibility, rather than restricting the random samples. -/
theorem gcd_coeff_zero_isUnit {K : Type*} [Field K] (a b : K[X])
    (ha0 : IsUnit (a.coeff 0)) : IsUnit ((EuclideanDomain.gcd a b).coeff 0) := by
  obtain ⟨u,hu⟩ := EuclideanDomain.gcd_dvd_left a b
  have h : IsUnit ((EuclideanDomain.gcd a b).coeff 0*u.coeff 0) := by
    rw [← mul_coeff_zero,← hu]
    exact ha0
  exact isUnit_of_mul_isUnit_left h

/-- The gcd degree is at most half the sum of the degrees. Hence the
first and last n−t coordinate windows cover all n coordinates. -/
theorem two_mul_gcd_degree_le_sum {K : Type*} [Field K] (a b : K[X])
    (ha : a≠0) (hb : b≠0) :
    2*(EuclideanDomain.gcd a b).natDegree≤a.natDegree+b.natDegree := by
  have h₁ := Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left a b) ha
  have h₂ := Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right a b) hb
  omega

#print axioms gcd_coeff_zero_isUnit
#print axioms two_mul_gcd_degree_le_sum
end AiMath.Littlewood
