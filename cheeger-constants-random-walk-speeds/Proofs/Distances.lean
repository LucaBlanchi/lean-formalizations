module
public import Proofs.Ranks

@[expose] public section
noncomputable section
namespace Cheeger.Circle
open Finset Classical
variable {θ : ℝ} {n i j : ℕ}

theorem plain {b : ℝ} (l : b ≤ phase θ i) (h : phase θ i < b+θ) : hit θ b i := by
  refine ⟨⌊i*θ⌋,?_⟩
  unfold phase Int.fract at *
  constructor <;> linarith

theorem wrap {b : ℝ} (l : b ≤ phase θ i + 1) (h : phase θ i + 1 < b+θ) : hit θ b i := by
  refine ⟨⌊i*θ⌋-1,?_⟩
  push_cast
  unfold phase Int.fract at *
  constructor <;> linarith

theorem within (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hj : j ∈ range n)
    (close : phase θ j - phase θ i < θ) :
    rank n θ j < rank n θ i + ⌈n*θ⌉₊ := by
  have sub : insert j (before n θ j) ⊆ before n θ i ∪ arc n θ (phase θ i) := by
    intro x hx
    have e : x ∈ range n ∧ phase θ x ≤ phase θ j := by
      rcases mem_insert.mp hx with rfl|hx
      · exact ⟨hj,le_rfl⟩
      exact ⟨(mem_filter.mp hx).1,prior_le (mem_filter.mp hx).2⟩
    by_cases h : prior θ x i
    · exact mem_union_left _ (mem_filter.mpr ⟨e.1,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨e.1,plain (prior_not h) (by linarith [e.2])⟩)
  have he := (card_le_card sub).trans (card_union_le _ _)
  rw [card_insert_of_notMem (not_in n θ j)] at he
  exact he.trans (Nat.add_le_add_left (arc_bound h0 h1 _ _) _)

theorem around (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hi : i ∈ range n) (lt : prior θ i j)
    (close : 1 + phase θ i - phase θ j < θ) :
    rank n θ i + n < rank n θ j + ⌈n*θ⌉₊ := by
  let A := insert i (before n θ i)
  let B := range n \ before n θ j
  have sub : A ∪ B ⊆ arc n θ (phase θ j) := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · have e : x ∈ range n ∧ phase θ x ≤ phase θ i := by
        rcases mem_insert.mp hx with rfl|hx
        · exact ⟨hi,le_rfl⟩
        exact ⟨(mem_filter.mp hx).1,prior_le (mem_filter.mp hx).2⟩
      have lo : 0 ≤ phase θ x := Int.fract_nonneg _
      have hj : phase θ j < 1 := Int.fract_lt_one _
      exact mem_filter.mpr ⟨e.1,wrap (by linarith) (by linarith [e.2])⟩
    obtain ⟨m,o⟩ := mem_sdiff.mp hx
    have l := prior_not (θ := θ) (i := x) (j := j) fun h => o (mem_filter.mpr ⟨m,h⟩)
    have t : phase θ x < 1 := Int.fract_lt_one _
    have li : 0 ≤ phase θ i := Int.fract_nonneg _
    exact mem_filter.mpr ⟨m,plain l (by linarith)⟩
  have dis : Disjoint A B := disjoint_left.mpr fun _ l r => (mem_sdiff.mp r).2 (ordered hi lt l)
  have he := (card_le_card sub).trans (arc_bound h0 h1 _ _)
  rw [card_union_of_disjoint dis] at he
  unfold A B at he
  rw [card_insert_of_notMem (not_in n θ i),card_sdiff_of_subset (show before n θ j ⊆ range n from filter_subset _ _),card_range] at he
  unfold rank
  omega

end Cheeger.Circle
