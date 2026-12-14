module

public import AiMath.LittlewoodWeightedCounting

@[expose] public section

namespace AiMath.Littlewood
open scoped BigOperators Classical

/-- Finite weighted counting with a different weight at each coordinate.
The product sums over the full word space, not over presumed independent
constraints on the event being counted. -/
theorem weighted_coordinate_word_count {ι α : Type*} [Fintype ι] [Fintype α]
    (P : (ι → α) → Prop) (w : ι → α → ℝ) (hw : ∀ i x, 0≤w i x)
    (a : ℝ) (ha : ∀ v, P v → a≤∏ i, w i (v i)) :
    (Nat.card {v : ι → α // P v}:ℝ)*a ≤ ∏ i, ∑ x, w i x := by
  calc
    _ = ∑ v∈Finset.univ.filter P, a := by rw [Nat.card_eq_fintype_card]; simp [Fintype.card_subtype]
    _ ≤ ∑ v∈Finset.univ.filter P, ∏ i, w i (v i) :=
      Finset.sum_le_sum (fun v hv => ha v (Finset.mem_filter.mp hv).2)
    _ ≤ ∑ v : ι → α, ∏ i, w i (v i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun v _ _ => Finset.prod_nonneg (fun i _ => hw i (v i)))
    _ = _ := (Fintype.prod_sum w).symm

#print axioms weighted_coordinate_word_count
end AiMath.Littlewood
