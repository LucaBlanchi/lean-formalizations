module

public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped Classical

/-- Multiplication by a fixed nonzero polynomial carries a strict degree
bound to the corresponding sum bound, including the zero polynomial. -/
theorem bounded_degree_mul {K : Type*} [Field K] {a b u : K[X]}
    (ha : a≠0) (hb : b≠0) (hu : u.degree<a.degree) :
    (b*u).degree < ((a.natDegree+b.natDegree:ℕ):WithBot ℕ) := by
  by_cases hu0 : u=0
  · simp [hu0]
  rw [degree_eq_natDegree hu0,degree_eq_natDegree ha] at hu
  have huN : u.natDegree<a.natDegree := by exact_mod_cast hu
  rw [degree_eq_natDegree (mul_ne_zero hb hu0),natDegree_mul hb hu0]
  exact_mod_cast (show b.natDegree+u.natDegree<a.natDegree+b.natDegree by omega)

/-- The bounded-degree image asserted in §2.3. No coprimality assumption
is required. The degree cap is the sum of the two polynomial degrees. -/
theorem bounded_gcd_image {K : Type*} [Field K] (a b p : K[X])
    (ha : a≠0) (hb : b≠0) :
    (∃ α β : K[X], α.degree<a.degree ∧ β.degree<b.degree ∧ b*α+a*β=p) ↔
      EuclideanDomain.gcd a b ∣ p ∧ p.degree<((a.natDegree+b.natDegree:ℕ):WithBot ℕ) := by
  constructor
  · rintro ⟨α,β,hα,hβ,rfl⟩
    constructor
    · exact dvd_add ((EuclideanDomain.gcd_dvd_right a b).mul_right α)
        ((EuclideanDomain.gcd_dvd_left a b).mul_right β)
    · apply lt_of_le_of_lt (degree_add_le _ _)
      apply max_lt
      · exact bounded_degree_mul ha hb hα
      · simpa only [Nat.add_comm] using bounded_degree_mul hb ha hβ
  · rintro ⟨hdiv,hp⟩
    obtain ⟨z,hz⟩ := hdiv
    let x := EuclideanDomain.gcdA a b*z
    let y := EuclideanDomain.gcdB a b*z
    have hxy : p=a*x+b*y := by
      rw [hz,EuclideanDomain.gcd_eq_gcd_ab]
      dsimp [x,y]
      ring
    let α := y % a
    let β := x+b*(y/a)
    have he : b*α+a*β=p := by
      calc
        b*α+a*β=a*x+b*(y%a+a*(y/a)) := by dsimp [α,β]; ring
        _=p := by rw [EuclideanDomain.mod_add_div,hxy]
    have hα : α.degree<a.degree := degree_mod_lt y ha
    refine ⟨α,β,hα,?_,he⟩
    by_cases hβ : β=0
    · simp [hβ,degree_eq_natDegree hb]
    have hsub : a*β=p-b*α := by rw [← he]; ring
    have hdeg : (a*β).degree<((a.natDegree+b.natDegree:ℕ):WithBot ℕ) := by
      rw [hsub]
      exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt hp (bounded_degree_mul ha hb hα))
    rw [degree_eq_natDegree (mul_ne_zero ha hβ),natDegree_mul ha hβ] at hdeg
    have hN : a.natDegree+β.natDegree<a.natDegree+b.natDegree := by exact_mod_cast hdeg
    rw [degree_eq_natDegree hβ,degree_eq_natDegree hb]
    exact_mod_cast (show β.natDegree<b.natDegree by omega)

#print axioms bounded_gcd_image
end AiMath.Littlewood
