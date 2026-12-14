module

public import OdlyzkoPoonen.Probability.FiniteBounds

@[expose] public section

namespace AiMath.Littlewood
open OdlyzkoPoonen
open scoped BigOperators Classical

/-- Uniform probability is independent of the chosen finite enumeration. -/
theorem uniformProbability_fintype_congr {α : Type*} (I J : Fintype α) (E : α → Prop) :
    @uniformProbability α I E=@uniformProbability α J E := by
  have h : I=J := Subsingleton.elim _ _
  cases h
  rfl

/-- An exact finite union formula when a sample can satisfy at most one
witness event. No independence or probabilistic disjointness is assumed. -/
theorem uniformProbability_exists_unique_eq_sum {α β : Type*} [Fintype α] [Fintype β]
    (E : β → α → Prop) (hunique : ∀ a i j,E i a → E j a → i=j) :
    uniformProbability (fun a => ∃ i,E i a)=∑ i,uniformProbability (E i) := by
  simp_rw [uniformProbability_eq_average_indicator]
  rw [← uniformAverage_sum]
  congr 1
  funext a
  by_cases hex : ∃ i,E i a
  · obtain ⟨i,hi⟩ := hex
    rw [if_pos (show ∃ i,E i a from ⟨i,hi⟩)]
    have he (j : β) : E j a ↔ j=i := ⟨fun hj => hunique a j i hj hi,fun hj => by simpa only [hj] using hi⟩
    simp_rw [he]
    simp
  · rw [if_neg hex]
    symm
    apply Finset.sum_eq_zero
    intro i _
    exact if_neg (fun hi => hex ⟨i,hi⟩)
end AiMath.Littlewood
