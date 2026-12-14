module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Tactic

@[expose] public section

namespace AiMath.Littlewood
open Polynomial

/-- Ambient-degree reversal preserves the exact number of nonzero
coefficients, even when cancellation lowers the actual degree. -/
theorem reflect_support_card (p : ℤ[X]) (n : ℕ) :
    (reflect n p).support.card = p.support.card := by
  rw [reflect_support, Finset.card_image_of_injective _ (revAt n).injective]

/-- The nonzero sparse difference remains nonzero after ambient reversal. -/
theorem reflect_nonzero (p : ℤ[X]) (n : ℕ) (hp : p ≠ 0) :
    reflect n p ≠ 0 := by simpa using hp

/-- The reversal step in Section 2.5. `u` is A - A† and C s * reflect e b
is B†. The degree bound is on u, not equality of its degree with d. -/
theorem large_divisor_after_reversal (u b : ℤ[X]) (s : ℤ) (d e : ℕ)
    (hu : u.natDegree ≤ d) (hb : b.natDegree ≤ e) :
    b ∣ reflect (d+e) (u * (C s * reflect e b)) := by
  have hbr : (reflect e b).natDegree ≤ e := by
    exact (natDegree_reflect_le).trans (max_le (le_refl e) hb)
  have hq : (C s * reflect e b).natDegree ≤ e := by
    calc
      _ ≤ (C s).natDegree + (reflect e b).natDegree := natDegree_mul_le
      _ ≤ e := by simpa using hbr
  rw [reflect_mul _ _ hu hq, reflect_C_mul, reflect_reflect]
  exact ⟨reflect d u * C s, by ring⟩

open scoped BigOperators
/-- The coefficient Euclidean norm is invariant under ambient reversal. -/
theorem reflect_square_sum (p : ℤ[X]) (n : ℕ) :
    (∑ i ∈ (reflect n p).support, (reflect n p).coeff i ^ 2) =
      ∑ i ∈ p.support, p.coeff i ^ 2 := by
  rw [reflect_support, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro i _
    simp only [coeff_reflect, revAt_invol]
  · intro a _ b _ h
    exact (revAt n).injective h

/-- Squared version of the 2 sqrt(n+1) bound for Q-P†. -/
theorem difference_square_sum {ι : Type*} [Fintype ι] (p q : ι → ℤ) (N : ℤ)
    (hp : ∑ i, p i*p i = N) (hq : ∑ i, q i*q i = N) :
    (∑ i, (q i-p i)*(q i-p i)) ≤ 4*N := by
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => show (q i-p i)*(q i-p i) ≤ 2*(q i*q i+p i*p i) by
      nlinarith [sq_nonneg (q i+p i)])
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hs
  rw [hp, hq] at hs
  linarith
#print axioms reflect_square_sum
#print axioms difference_square_sum
#print axioms reflect_support_card
#print axioms reflect_nonzero
#print axioms large_divisor_after_reversal
end AiMath.Littlewood
