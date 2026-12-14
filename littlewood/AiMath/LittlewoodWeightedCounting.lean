module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic

@[expose] public section

namespace AiMath.Littlewood
open scoped BigOperators Classical

/-- Finite product counting with nonnegative weights. Every member of the
specified event has weight at least a. No independence or probability measure
is assumed; the product identity sums over the entire finite word space. -/
theorem weighted_word_count {ι α : Type*} [Fintype ι] [Fintype α]
    (P : (ι → α) → Prop) (w : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    (a : ℝ) (ha : ∀ v, P v → a ≤ ∏ i, w (v i)) :
    (Nat.card {v : ι → α // P v} : ℝ)*a ≤ (∑ x, w x)^Fintype.card ι := by
  calc
    _ = ∑ v ∈ Finset.univ.filter P, a := by rw [Nat.card_eq_fintype_card]; simp [Fintype.card_subtype]
    _ ≤ ∑ v ∈ Finset.univ.filter P, ∏ i, w (v i) :=
      Finset.sum_le_sum (fun v hv => ha v (Finset.mem_filter.mp hv).2)
    _ ≤ ∑ v : ι → α, ∏ i, w (v i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun v _ _ => Finset.prod_nonneg (fun i _ => hw (v i)))
    _ = _ := by
      rw [← Fintype.prod_sum]
      simp

#print axioms weighted_word_count
end AiMath.Littlewood
