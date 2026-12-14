module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Tactic

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped BigOperators

/-- Coefficients through j of a product depend only on the two prefixes. -/
theorem product_prefix {R : Type*} [CommSemiring R]
    (a b c d : R[X]) (j : ℕ)
    (ha : ∀ i ≤ j, a.coeff i = c.coeff i)
    (hb : ∀ i ≤ j, b.coeff i = d.coeff i) :
    (a*b).coeff j = (c*d).coeff j := by
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have he := Finset.mem_antidiagonal.mp hx
  rw [ha x.1 (by omega), hb x.2 (by omega)]

/-- The linear endpoint terms and strictly earlier convolution terms. -/
theorem product_outer {R : Type*} [CommRing R] (a b : R[X]) (ha : a.coeff 0 = 1)
    (hb : b.coeff 0 = 1) {j : ℕ} (hj : 0 < j) :
    (a*b).coeff j = a.coeff j + b.coeff j +
      ∑ i ∈ Finset.Ico 1 j, a.coeff i * b.coeff (j-i) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i k => a.coeff i * b.coeff k)]
  rw [Finset.sum_range_succ]
  have hs := Finset.sum_range_add_sum_Ico
    (fun i => a.coeff i * b.coeff (j-i)) (show 1 ≤ j by omega)
  rw [← hs]
  simp [ha, hb]
  ring

/-- Equation (2.7), valid for arbitrary integer coefficients and all positive
indices. Each summand on the right uses indices strictly smaller than j. -/
theorem current_equation (pl ph ql qh : ℤ[X])
    (hpl : pl.coeff 0 = 1) (hph : ph.coeff 0 = 1)
    (hql : ql.coeff 0 = 1) (hqh : qh.coeff 0 = 1)
    (heq : pl*ph = ql*qh) {j : ℕ} (hj : 0 < j) :
    pl.coeff j + ph.coeff j - ql.coeff j - qh.coeff j =
      ∑ i ∈ Finset.Ico 1 j,
        (ql.coeff i * qh.coeff (j-i) - pl.coeff i * ph.coeff (j-i)) := by
  have h := congrArg (fun p : ℤ[X] => p.coeff j) heq
  rw [product_outer pl ph hpl hph hj, product_outer ql qh hql hqh hj] at h
  rw [Finset.sum_sub_distrib]
  linarith

/-- Exact dependency statement for the right side of (2.7). -/
theorem current_rhs_prefix (p h q k p' h' q' k' : ℤ[X]) (j : ℕ)
    (hp : ∀ i < j, p.coeff i = p'.coeff i)
    (hh : ∀ i < j, h.coeff i = h'.coeff i)
    (hq : ∀ i < j, q.coeff i = q'.coeff i)
    (hk : ∀ i < j, k.coeff i = k'.coeff i) :
    (∑ i ∈ Finset.Ico 1 j, (q.coeff i*k.coeff (j-i)-p.coeff i*h.coeff (j-i))) =
    ∑ i ∈ Finset.Ico 1 j, (q'.coeff i*k'.coeff (j-i)-p'.coeff i*h'.coeff (j-i)) := by
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hi0,hij⟩ := Finset.mem_Ico.mp hi
  rw [hp i hij, hq i hij, hk (j-i) (by omega), hh (j-i) (by omega)]

/-- Revealing one new coefficient in each factor affects the product
coefficient only by their sum. All earlier coefficients are fixed. -/
theorem product_fresh_increment {R : Type*} [CommRing R] (a b c d : R[X]) {j : ℕ} (hj : 0 < j)
    (ha0 : a.coeff 0 = 1) (hb0 : b.coeff 0 = 1)
    (hc0 : c.coeff 0 = 1) (hd0 : d.coeff 0 = 1)
    (ha : ∀ i < j, a.coeff i = c.coeff i)
    (hb : ∀ i < j, b.coeff i = d.coeff i) :
    (c*d).coeff j - (a*b).coeff j =
      (c.coeff j-a.coeff j) + (d.coeff j-b.coeff j) := by
  have hs : (∑ i ∈ Finset.Ico 1 j, a.coeff i*b.coeff (j-i)) =
      ∑ i ∈ Finset.Ico 1 j, c.coeff i*d.coeff (j-i) := by
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hi0,hij⟩ := Finset.mem_Ico.mp hi
    rw [ha i hij, hb (j-i) (by omega)]
  rw [product_outer c d hc0 hd0 hj, product_outer a b ha0 hb0 hj, hs]
  ring

#print axioms product_fresh_increment
#print axioms product_prefix
#print axioms product_outer
#print axioms current_equation
#print axioms current_rhs_prefix
end AiMath.Littlewood
