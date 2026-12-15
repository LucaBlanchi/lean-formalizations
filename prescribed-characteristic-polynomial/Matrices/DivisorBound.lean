module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section


open Finset
namespace Matrices

/-- At a small prime, bound e + 1 in groups of k consecutive integers. -/
theorem divisorBound_local {k p : ℕ} (hk : 0 < k) (hp : 2 ≤ p) (e : ℕ) :
    (e+1)^k ≤ (if p < 2^k then k^k else 1) * p^e := by
  split
  · have h : e+1 ≤ (e/k+1)*k := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
    have h' : e/k + 1 ≤ p^(e/k) := Nat.lt_pow_self hp
    calc
      _ ≤ ((p^(e/k))*k)^k := Nat.pow_le_pow_left (le_trans h (Nat.mul_le_mul_right _ h')) _
      _ = k^k * p^((e/k)*k) := by rw [mul_pow, mul_comm, pow_mul]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self e k))
  · rename_i h
    rw [one_mul]
    have h' : e+1 ≤ 2^e := Nat.lt_pow_self (by decide)
    calc
      _ ≤ (2^e)^k := Nat.pow_le_pow_left h' _
      _ = (2^k)^e := by rw [← pow_mul, ← pow_mul, Nat.mul_comm e]
      _ ≤ _ := Nat.pow_le_pow_left (le_of_not_gt h) _

/-- Uniform subpower bound for the divisor count in the resultant sieve. -/
theorem divisorBound (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → n.divisors.card ^ k ≤ C * n := by
  refine ⟨(k^k)^(2^k), fun n hn => ?_⟩
  rw [Nat.card_divisors hn.ne', ← prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < 2^k then k^k else 1) * p^(n.factorization p) := by
      exact prod_le_prod fun p hp =>
        divisorBound_local hk (Nat.prime_of_mem_primeFactors hp).two_le _
    _ ≤ _ := by
      rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn.ne',
        ← prod_filter (fun p => p < 2^k) (fun _ => k^k), prod_const]
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_right (Nat.pow_pos hk)
      apply le_trans (card_le_card (t := range (2^k)) _)
      · exact le_of_eq (card_range _)
      · intro p hp
        exact mem_range.mpr (mem_filter.mp hp).2

end Matrices
