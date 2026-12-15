module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Matrices.PairProduct
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Tactic.Ring

@[expose] public section


namespace Matrices
open Finset

theorem pair_sum {ι A : Type*} [Fintype ι] [LinearOrder ι] [AddCommMonoid A]
    (f : ι → ι → A) :
    (∑ i, ∑ j, f i j) = (∑ i, f i i) + ∑ i, ∑ j with i < j, (f i j + f j i) := by
  have h := pair_product (fun i j => Multiplicative.ofAdd (f i j))
  exact congrArg Multiplicative.toAdd h

theorem flag_dimension {r : ℕ} (k : Fin r → ℕ) :
    (∑ i, k i)^2 = (∑ i, (k i)^2) + 2 * ∑ i, ∑ j with i < j, k i * k j := by
  have h := pair_sum (fun i j => k i * k j)
  simp only [← sum_mul, ← mul_sum, ← pow_two] at h
  rw [h]
  congr 1
  have he (i j) : k i * k j + k j * k i = 2 * (k i * k j) := by ring
  simp only [he, mul_sum]

theorem flag_count_dimension {r : ℕ} (k : Fin r → ℕ) :
    (∑ i, (k i)^2) + (∑ i, ∑ j with i < j, k i * k j) =
      (∑ i, k i)^2 - (∑ i, ∑ j with i < j, k i * k j) := by
  have := flag_dimension k
  omega
end Matrices
