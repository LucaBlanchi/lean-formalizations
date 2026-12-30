module
public import Proofs.Permutations.Fiber

@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

variable {V : Type} [Fintype V] {n j l : ℕ}

open Equiv

def ball (s : Finset V) (l : ℕ) : Finset (Finset V) :=
  ((univ.powersetCard s.card).filter fun t => (t \ s).card ≤ l)

theorem ball_size (s : Finset V) (h : s.card + l ≤ Fintype.card V) :
    (ball s l).card ≤ (Fintype.card V).choose l ^ 2 := by
  let T := (univ : Finset V).powersetCard l
  let g := fun p : Finset V × Finset V => (s ∪ p.1) \ p.2
  have hs : ball s l ⊆ (T ×ˢ T).image g := by
    intro t ht
    obtain ⟨hc,hd⟩ := mem_filter.mp ht
    have hc' := (mem_powersetCard.mp hc).2
    have hu : (s ∪ t).card ≤ s.card + l := by
      rw [union_comm, ← sdiff_union_self_eq_union]
      rw [add_comm s.card]
      exact card_union_le _ _ |>.trans (Nat.add_le_add_right hd _)
    obtain ⟨u,hut,he⟩ := exists_superset_card_eq hu h
    have hs' : s ⊆ u := subset_union_left.trans hut
    have ht' : t ⊆ u := subset_union_right.trans hut
    refine mem_image.mpr ⟨(u \ s,u \ t),mem_product.mpr ⟨?_,?_⟩,?_⟩
    · exact mem_powersetCard.mpr ⟨subset_univ _,by rw [card_sdiff_of_subset hs', he];omega⟩
    · exact mem_powersetCard.mpr ⟨subset_univ _,by rw [card_sdiff_of_subset ht',he,hc'];omega⟩
    · change (s ∪ (u \ s)) \ (u \ t) = t
      apply Finset.ext
      intro x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      have h1 : x ∈ s → x ∈ u := fun h => hs' h
      have h2 : x ∈ t → x ∈ u := fun h => ht' h
      tauto
  exact (card_le_card hs).trans (card_image_le.trans (by simp [T,card_powersetCard,pow_two]))

def closeTo (s : Finset V) (l : ℕ) := (ball s l).biUnion (hit s)

theorem close_count (s : Finset V) (h : s.card + l ≤ Fintype.card V) :
    (closeTo s l).card ≤ (Fintype.card V).choose l ^ 2 * (hit s s).card := by
  refine card_biUnion_le.trans ?_
  calc
    _ = ∑ _ ∈ ball s l, (hit s s).card := sum_congr rfl fun t ht =>
      eq_hit _ _ _ (mem_powersetCard.mp (mem_filter.mp ht).1).2
    _ ≤ (Fintype.card V).choose l ^ 2 * (hit s s).card := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (ball_size s h)

end SoficEntropy.Permutations
