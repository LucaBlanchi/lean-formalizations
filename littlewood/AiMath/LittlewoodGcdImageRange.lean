module

public import AiMath.LittlewoodGcdImage

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped Classical

/-- An exact degree bound on a nonzero polynomial multiple, including a
zero multiplier and the boundary n=degree(g). -/
theorem bounded_multiple_iff {K : Type*} [Field K] (g p : K[X]) (n : ℕ)
    (hg : g≠0) (hgn : g.natDegree≤n) :
    (g ∣ p ∧ p.degree<(n:WithBot ℕ)) ↔
      ∃ h : K[X], h.degree<((n-g.natDegree:ℕ):WithBot ℕ) ∧ p=g*h := by
  constructor
  · rintro ⟨⟨h,rfl⟩,hp⟩
    refine ⟨h,?_,rfl⟩
    by_cases hh : h=0
    · simp [hh]
    rw [degree_eq_natDegree (mul_ne_zero hg hh),natDegree_mul hg hh] at hp
    have hN : g.natDegree+h.natDegree<n := by exact_mod_cast hp
    rw [degree_eq_natDegree hh]
    exact_mod_cast (show h.natDegree<n-g.natDegree by omega)
  · rintro ⟨h,hh,rfl⟩
    refine ⟨dvd_mul_right _ _,?_⟩
    by_cases hh0 : h=0
    · simp [hh0]
    rw [degree_eq_natDegree hh0] at hh
    have hN : h.natDegree<n-g.natDegree := by exact_mod_cast hh
    rw [degree_eq_natDegree (mul_ne_zero hg hh0),natDegree_mul hg hh0]
    exact_mod_cast (show g.natDegree+h.natDegree<n by omega)

/-- Literal image equality from §2.3: the image is g times the space of
polynomials of degree less than d+e−degree(g). Valid over every field. -/
theorem bounded_gcd_image_range {K : Type*} [Field K] (a b p : K[X])
    (ha : a≠0) (hb : b≠0) :
    (∃ α β : K[X], α.degree<a.degree ∧ β.degree<b.degree ∧ b*α+a*β=p) ↔
      ∃ h : K[X],
        h.degree<((a.natDegree+b.natDegree-(EuclideanDomain.gcd a b).natDegree:ℕ):WithBot ℕ) ∧
          p=EuclideanDomain.gcd a b*h := by
  rw [bounded_gcd_image a b p ha hb]
  apply bounded_multiple_iff
  · intro h
    exact ha (EuclideanDomain.gcd_eq_zero_iff.mp h).1
  · have h := Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left a b) ha
    omega

#print axioms bounded_gcd_image_range
end AiMath.Littlewood
