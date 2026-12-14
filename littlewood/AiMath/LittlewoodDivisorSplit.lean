module

public import AiMath.LittlewoodDivisorCode
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace AiMath.Littlewood
open Polynomial UniqueFactorizationMonoid
open scoped BigOperators Classical

/-- The factor-choice bound after separating a finite pool from factors with
small total multiplicity. This is the counting step used for low-degree
cyclotomic factors; it neither assumes squarefreeness nor discards multiplicities. -/
theorem factor_choices_split_bound {ι : Type*} [DecidableEq ι] (s pool : Finset ι) (m : ι → ℕ)
    (M r : ℕ) (hsmall : ∀ i ∈ s, i ∈ pool → m i ≤ M)
    (hlarge : ∑ i ∈ s.filter (fun i => i ∉ pool), m i ≤ r) :
    ∏ i ∈ s, (m i+1) ≤ (M+1)^pool.card * 2^r := by
  rw [← Finset.prod_filter_mul_prod_filter_not s (fun i => i ∈ pool)]
  apply Nat.mul_le_mul
  · calc
      _ ≤ (M+1)^(s.filter (fun i => i ∈ pool)).card :=
        Finset.prod_le_pow_card _ _ _ (by
          intro i hi
          obtain ⟨his,hip⟩ := Finset.mem_filter.mp hi
          exact Nat.add_le_add_right (hsmall i his hip) 1)
      _ ≤ (M+1)^pool.card := by
        apply Nat.pow_le_pow_right (by omega)
        exact Finset.card_le_card (by intro i hi; exact (Finset.mem_filter.mp hi).2)
  · calc
      _ ≤ ∏ i ∈ s.filter (fun i => i ∉ pool), 2^(m i) :=
        Finset.prod_le_prod (fun i _ => (m i).lt_two_pow_self.succ_le)
      _ = 2^(∑ i ∈ s.filter (fun i => i ∉ pool), m i) :=
        Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ 2^r := Nat.pow_le_pow_right (by norm_num) hlarge

/-- Apply the split to every monic divisor of an arbitrary nonzero polynomial
over a unique factorization domain. -/
theorem monic_divisor_card_le_split {R : Type*} [CommRing R] [DecidableEq R] [IsDomain R]
    [NormalizationMonoid R] [UniqueFactorizationMonoid R] (D : R[X]) (hD : D ≠ 0)
    (pool : Finset R[X]) (M r : ℕ)
    (hsmall : ∀ p ∈ (normalizedFactors D).toFinset,
      p ∈ pool → (normalizedFactors D).count p ≤ M)
    (hlarge : ∑ p ∈ (normalizedFactors D).toFinset.filter (fun p => p ∉ pool),
      (normalizedFactors D).count p ≤ r) :
    Nat.card (MonicDivisor D) ≤ (M+1)^pool.card * 2^r := by
  exact (monic_divisor_card_le_factor_choices D hD).trans
    (factor_choices_split_bound _ pool (fun p => (normalizedFactors D).count p) M r hsmall (by
      convert hlarge using 1))

#print axioms monic_divisor_card_le_split
end AiMath.Littlewood
