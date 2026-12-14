module

public import Mathlib.NumberTheory.Bertrand
public import OdlyzkoPoonen.Arithmetic.PrimeIntervals
public import Mathlib.Tactic

@[expose] public section

namespace AiMath.Littlewood
open Nat OdlyzkoPoonen
open scoped Classical BigOperators

/-- The contribution of primes at most 2n/3 to the central binomial
coefficient. The usual Erdős argument, without assuming the absence of
primes in the final dyadic interval. -/
theorem centralBinom_small_factor_product_le {n : ℕ} (hn : 2<n) :
    (∏ p∈Finset.range (2*n/3+1),p^(centralBinom n).factorization p)≤
      (2*n)^Nat.sqrt (2*n)*4^(2*n/3) := by
  have npos : 0<n := by omega
  have n2pos : 1≤2*n := by omega
  let S := {p∈Finset.range (2*n/3+1) | p.Prime}
  let f (p : ℕ) := p^(centralBinom n).factorization p
  have hfilter : ∏ p∈S,f p=∏ p∈Finset.range (2*n/3+1),f p := by
    apply Finset.prod_filter_of_ne
    intro p _ hp
    contrapose hp
    dsimp [f]
    rw [factorization_eq_zero_of_not_prime _ hp,pow_zero]
  change (∏ p∈Finset.range (2*n/3+1),f p)≤_
  rw [← hfilter,← Finset.prod_filter_mul_prod_filter_not S (·≤Nat.sqrt (2*n))]
  apply Nat.mul_le_mul
  · calc
      _≤(2*n)^((S.filter (·≤Nat.sqrt (2*n))).card) :=
        Finset.prod_le_pow_card _ _ _ (by intro p _; exact pow_factorization_choose_le (by omega))
      _≤_ := by
        apply Nat.pow_le_pow_right n2pos
        apply le_trans (Finset.card_le_card (show S.filter (·≤Nat.sqrt (2*n))⊆Finset.Icc 1 (Nat.sqrt (2*n)) from ?_))
        · simp
        · intro p hp
          obtain ⟨hS,hpmax⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hS).2.one_lt.le,hpmax⟩
  · apply le_trans _ (primorial_le_four_pow (2*n/3))
    apply le_trans (Finset.prod_le_prod (show ∀ p∈S.filter (fun p => ¬p≤Nat.sqrt (2*n)),f p≤p from ?_))
    · apply Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
      intro p hp _
      exact (Finset.mem_filter.mp hp).2.one_lt.le
    · intro p hp
      obtain ⟨hS,hsqrt⟩ := Finset.mem_filter.mp hp
      have hp1 := (Finset.mem_filter.mp hS).2.one_lt.le
      apply (Nat.pow_le_pow_right hp1 (factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hsqrt)))).trans
      simp

/-- Retain the large-prime product in Erdős's central-binomial bound.
The primes in (2n/3,n] contribute zero exponent. -/
theorem centralBinom_le_small_cost_mul_dyadic_product {n : ℕ} (hn : 2<n) :
    centralBinom n≤(2*n)^Nat.sqrt (2*n)*4^(2*n/3)*primeIntervalProduct n (2*n) := by
  let f (p : ℕ) := p^(centralBinom n).factorization p
  have hcut : 2*n/3+1≤2*n+1 := by omega
  have hsplit : centralBinom n=
      (∏ p∈Finset.range (2*n/3+1),f p)*
        (∏ p∈Finset.Ico (2*n/3+1) (2*n+1),f p) := by
    rw [Finset.prod_range_mul_prod_Ico f hcut]
    exact (prod_pow_factorization_centralBinom n).symm
  have htail : (∏ p∈Finset.Ico (2*n/3+1) (2*n+1),f p)=
      ∏ p∈primesInInterval n (2*n),f p := by
    symm
    apply Finset.prod_subset
    · intro p hp
      obtain ⟨_,hpn,hpmax⟩ := mem_primesInInterval.mp hp
      apply Finset.mem_Ico.mpr
      omega
    · intro p hp hnot
      obtain ⟨hpmin,hpmax⟩ := Finset.mem_Ico.mp hp
      dsimp [f]
      by_cases hprime : p.Prime
      · have hpn : p≤n := by
          by_contra h
          exact hnot (mem_primesInInterval.mpr ⟨hprime,by omega,by omega⟩)
        have hthree : 2*n<3*p := by omega
        rw [factorization_centralBinom_of_two_mul_self_lt_three_mul hn hpn hthree,pow_zero]
      · rw [factorization_eq_zero_of_not_prime _ hprime,pow_zero]
  rw [hsplit,htail]
  apply Nat.mul_le_mul (centralBinom_small_factor_product_le hn)
  apply Finset.prod_le_prod
  intro p hp
  obtain ⟨hprime,hpn,_⟩ := mem_primesInInterval.mp hp
  have h2p := Nat.mul_le_mul_right p hprime.two_le
  have hsquare : 2*n<p^2 := by nlinarith
  exact (Nat.pow_le_pow_right hprime.one_lt.le (factorization_choose_le_one hsquare)).trans (by simp)

#print axioms centralBinom_le_small_cost_mul_dyadic_product
end AiMath.Littlewood
