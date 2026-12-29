module
public import Proofs.Quotients
public import Mathlib.Data.Fintype.Sets
public import Mathlib.NumberTheory.Divisors

@[expose] public section
noncomputable section
namespace WordTests
open Finset
open scoped Classical

instance subgroupFinite {G : Type} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H => (H : Set G)) SetLike.coe_injective

variable {I : Type} [PartialOrder I] [Fintype I]

def above (i : I) := univ.filter (i < ·)
def over (i : I) := univ.filter (i ≤ ·)

@[simp] theorem mem_above {i j : I} : j ∈ above i ↔ i < j := by simp [above]
@[simp] theorem mem_over {i j : I} : j ∈ over i ↔ i ≤ j := by simp [over]

theorem over_eq (i : I) : over i = insert i (above i) := by
  ext j
  simp [le_iff_eq_or_lt,eq_comm]

theorem above_lt {i j : I} (h : i < j) : (above j).card < (above i).card := by
  apply card_lt_card
  refine ⟨fun _ ha => mem_above.mpr (h.trans (mem_above.mp ha)),fun hh => ?_⟩
  exact lt_irrefl _ (mem_above.mp (hh (mem_above.mpr h)))

def weight (a : I → ℝ) (i : I) : ℝ :=
  a i - ∑ j ∈ (above i).attach, weight a j.val
termination_by (above i).card
decreasing_by exact above_lt (mem_above.mp j.property)

theorem weight_eq (a : I → ℝ) (i : I) : weight a i = a i - ∑ j ∈ above i, weight a j := by
  rw [weight,Finset.sum_attach (above i) (weight a)]

theorem weights (a : I → ℝ) (i : I) : ∑ j ∈ over i, weight a j = a i := by
  rw [over_eq,sum_insert (by simp),weight_eq a i,sub_add_cancel]

theorem invert {f g : I → ℝ} (h : ∀ i, ∑ j ∈ over i, f j = ∑ j ∈ over i, g j)
    (i : I) : f i = g i := by
  have he := h i
  rw [over_eq,sum_insert (by simp),sum_insert (by simp)] at he
  have hh : ∑ j ∈ above i, f j = ∑ j ∈ above i, g j :=
    sum_congr rfl fun j hj => invert h j
  rw [hh] at he
  exact add_right_cancel he
termination_by (above i).card
decreasing_by exact above_lt (mem_above.mp hj)

end WordTests
