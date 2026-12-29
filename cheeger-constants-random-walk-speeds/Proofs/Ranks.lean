module
public import Proofs.Arc

@[expose] public section
noncomputable section
namespace Cheeger.Circle
open Finset Classical
variable {θ : ℝ} {n i j : ℕ}

def phase (θ : ℝ) (i : ℕ) := Int.fract (i*θ)

def prior (θ : ℝ) (i j : ℕ) := phase θ i < phase θ j ∨ phase θ i = phase θ j ∧ i < j

def before (n : ℕ) (θ : ℝ) (i : ℕ) := (range n).filter fun z => prior θ z i

def rank (n : ℕ) (θ : ℝ) (i : ℕ) := (before n θ i).card

theorem prior_not (h : ¬prior θ i j) : phase θ j ≤ phase θ i :=
  le_of_not_gt fun e => h (.inl e)

theorem prior_le (h : prior θ i j) : phase θ i ≤ phase θ j := by
  rcases h with h|⟨h,_⟩; exact h.le; exact h.le

theorem either (h : i ≠ j) : prior θ i j ∨ prior θ j i := by
  rcases lt_trichotomy (phase θ i) (phase θ j) with l|e|g
  · exact .inl (.inl l)
  · rcases h.lt_or_gt with lt|gt
    · exact .inl (.inr ⟨e,lt⟩)
    exact .inr (.inr ⟨e.symm,gt⟩)
  exact .inr (.inl g)

@[simp] theorem not_in (n : ℕ) (θ : ℝ) (i : ℕ) : i ∉ before n θ i := by
  intro h; have hp := (mem_filter.mp h).2; simp [prior] at hp

theorem rank_lt (hi : i ∈ range n) : rank n θ i < n := by
  have he : insert i (before n θ i) ⊆ range n := insert_subset hi (filter_subset _ _)
  have := card_le_card he
  rw [card_insert_of_notMem (not_in n θ i),card_range] at this
  exact this

theorem ordered (hi : i ∈ range n) (h : prior θ i j) :
    insert i (before n θ i) ⊆ before n θ j := by
  apply insert_subset (mem_filter.mpr ⟨hi,h⟩)
  intro x hx
  obtain ⟨hx,l⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx,?_⟩
  rcases l with l|⟨el,hl⟩
  · exact .inl (l.trans_le (prior_le h))
  rcases h with h|⟨e,he⟩
  · exact .inl (el.trans_lt h)
  exact .inr ⟨el.trans e,hl.trans he⟩

theorem rank_mono (hi : i ∈ range n) (h : prior θ i j) :
    rank n θ i < rank n θ j := by
  have := card_le_card (ordered hi h)
  rw [card_insert_of_notMem (not_in n θ i)] at this
  exact this

theorem rank_inj : Set.InjOn (rank n θ) (range n) := by
  intro i hi j hj eq
  by_contra ne
  rcases either (θ := θ) ne with h|h
  · exact (rank_mono hi h).ne eq
  exact (rank_mono hj h).ne eq.symm

theorem gap (h : (rule θ).allow ((j:ℤ)-i)) :
    phase θ j - phase θ i < θ ∨ 1 + phase θ i - phase θ j < θ := by
  obtain ⟨_,z,hz⟩ := h
  push_cast at hz
  obtain ⟨lo,hi⟩ := abs_lt.mp hz
  by_cases e : z ≤ ⌊j*θ⌋ - ⌊i*θ⌋
  · have hh : (z:ℝ) ≤ (⌊j*θ⌋:ℝ) - ⌊i*θ⌋ := by exact_mod_cast e
    left; unfold phase Int.fract; linarith
  have hh : (⌊j*θ⌋:ℝ) - ⌊i*θ⌋ + 1 ≤ z := by exact_mod_cast (show ⌊j*θ⌋ - ⌊i*θ⌋ + 1 ≤ z by omega)
  right; unfold phase Int.fract; linarith

end Cheeger.Circle
