module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Tactic

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped BigOperators

/-- If the lower coefficients of q vanish, only the constant coefficient of
p contributes to coefficient k of their product. Valid over rings with zero
divisors, in particular Z/4Z. -/
theorem coeff_mul_of_initial_zeros {R : Type*} [CommRing R] (p q : R[X]) (k : ℕ)
    (hq : ∀ j < k, q.coeff j=0) : (p*q).coeff k=p.coeff 0*q.coeff k := by
  rw [coeff_mul]
  apply Finset.sum_eq_single (0,k)
  · intro j hj hne
    have hjk : j.1+j.2=k := Finset.mem_antidiagonal.mp hj
    have hlt : j.2<k := by
      by_contra hn
      have he : j=(0,k) := Prod.ext (by omega) (by omega)
      exact hne he
    rw [hq j.2 hlt,mul_zero]
  · intro hn
    exact False.elim (hn (by simp))

/-- Multiplication by a polynomial with invertible constant term is
injective on every finite coefficient prefix. No field or integral-domain
hypothesis is used. -/
theorem product_prefix_cancel {R : Type*} [CommRing R] (p q r : R[X])
    (hp : IsUnit (p.coeff 0)) (m : ℕ)
    (hprod : ∀ j ≤ m, (p*q).coeff j=(p*r).coeff j) :
    ∀ j ≤ m, q.coeff j=r.coeff j := by
  have hz : ∀ j ≤ m, (p*(q-r)).coeff j=0 := by
    intro j hj
    rw [mul_sub,coeff_sub,hprod j hj,sub_self]
  have hzero : ∀ j : ℕ, j ≤ m → (q-r).coeff j=0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      have h := coeff_mul_of_initial_zeros p (q-r) j (fun i hi => ih i hi (by omega))
      have heq : p.coeff 0*(q-r).coeff j=p.coeff 0*0 := by
        rw [← h,hz j hj,mul_zero]
      exact hp.mul_left_cancel heq
  intro j hj
  exact sub_eq_zero.mp (by simpa only [coeff_sub] using hzero j hj)

#print axioms product_prefix_cancel
end AiMath.Littlewood
