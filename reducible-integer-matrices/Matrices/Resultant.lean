module

public import Matrices.IntervalCover
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Int.GCD

@[expose] public section


namespace Matrices

open Polynomial

/-- §5. Bézout's identity for the resultant at fixed degree bounds survives
specialization, even when the degree of the second polynomial drops. The
zero-by-zero determinant is 1, so at least one bound must be positive. -/
theorem gcd_eval_dvd_resultant
    {m n : ℕ} (P G : ℤ[X]) (hP : P.natDegree ≤ m) (hG : G.natDegree ≤ n)
    (h : m ≠ 0 ∨ n ≠ 0) (t : ℤ) :
    (Int.gcd (P.eval t) (G.eval t) : ℤ) ∣ P.resultant G m n := by
  obtain ⟨U, V, _, _, hUV⟩ := exists_mul_add_mul_eq_C_resultant P G hP hG h
  have he := congrArg (Polynomial.eval t) hUV
  rw [eval_add, eval_mul, eval_mul, eval_C] at he
  rw [← he]
  exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
    (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)

/-- §5. For nonzero resultant, sum the interval estimate over its positive
divisors at least Q. The degree bound n may exceed the degree of G. -/
theorem card_large_gcd_interval
    {m n D Q : ℕ} (a : ℤ) (T : ℕ) {P G : ℤ[X]}
    (hP : P.Monic) (hm : P.natDegree = m) (hG : G.natDegree ≤ n)
    (h : m ≠ 0 ∨ n ≠ 0) (hR : P.resultant G m n ≠ 0)
    (hD : D ^ ((m+1).choose 2) < Q) :
    ((Finset.Icc a (a + T)).filter fun t => Q ≤ Int.gcd (P.eval t) (G.eval t)).card ≤
      (P.resultant G m n).natAbs.divisors.card * ((T / (D + 1) + 1) * m) := by
  let R := P.resultant G m n
  let qs := R.natAbs.divisors.filter fun q => Q ≤ q
  let roots (q : ℕ) := (Finset.Icc a (a + T)).filter fun t => (q : ℤ) ∣ P.eval t
  have hc : ((Finset.Icc a (a + T)).filter fun t => Q ≤ Int.gcd (P.eval t) (G.eval t))
      ⊆ qs.biUnion roots := by
    intro t ht
    obtain ⟨htI, hQ⟩ := Finset.mem_filter.mp ht
    let q := Int.gcd (P.eval t) (G.eval t)
    have hdiv : q ∣ R.natAbs := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr
        (gcd_eval_dvd_resultant P G hm.le hG h t)
    have hq : q ∈ qs := Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hdiv, Int.natAbs_ne_zero.mpr hR⟩, hQ⟩
    exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr
      ⟨htI, Int.gcd_dvd_left _ _⟩⟩
  calc
    _ ≤ (qs.biUnion roots).card := Finset.card_le_card hc
    _ ≤ ∑ q ∈ qs, (roots q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ qs, (T / (D + 1) + 1) * m := by
      apply Finset.sum_le_sum
      intro q hq
      exact card_roots_mod_interval a q T hP hm (D := D) (by
        rw [Int.natAbs_natCast]
        exact hD.trans_le (Finset.mem_filter.mp hq).2)
    _ ≤ _ := by
      rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)

end Matrices
