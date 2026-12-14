module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Tactic

@[expose] public section

namespace AiMath.Littlewood
open Polynomial

/-- The completion argument for (2.1): multiples of a fixed nonzero divisor
are uniquely determined by their coefficients at indices at least its degree.
It holds for arbitrary integer coefficients, with no bound on their size. -/
theorem fixed_divisor_tail_injective (J P Q : ℤ[X])
    (hp : J ∣ P) (hq : J ∣ Q)
    (ht : ∀ i, J.natDegree ≤ i → P.coeff i = Q.coeff i) : P=Q := by
  by_contra h
  have hn : P-Q ≠ 0 := sub_ne_zero.mpr h
  have hd : J ∣ P-Q := dvd_sub hp hq
  have hdeg := natDegree_le_of_dvd hd hn
  have hc : (P-Q).coeff (P-Q).natDegree ≠ 0 := by
    exact leadingCoeff_ne_zero.mpr hn
  apply hc
  rw [coeff_sub, ht _ hdeg, sub_self]

#print axioms fixed_divisor_tail_injective
end AiMath.Littlewood
