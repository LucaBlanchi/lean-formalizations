module

public import Proofs.Gains.Ordered

/-! Between successive dirty targets discard just the first and last
clean blocks. The remaining blocks have two clean boundary edges. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {B j i k e f g : ℕ} {a : Trace B} {b : Board} {c : Coding b a j} {u v t : Coord}

namespace Reps
variable (r : Reps c)

def cleanEdges := (axes r.good).image r.id
def dirty := long a (threshold b.s) B \ r.cleanEdges
def gap (i : ℕ) := (r.dirty.filter fun e => e < r.anchor i).card
def Bracket (i : ℕ) := ∃ k ∈ r.good, ∃ l ∈ r.good,
  r.anchor k < r.anchor i ∧ r.anchor i < r.anchor l ∧
  r.gap k = r.gap i ∧ r.gap l = r.gap i
def isolated := r.good.filter r.Bracket

lemma dirty_bound (h : j ≤ 4*b.I.card+g) : r.dirty.card ≤ 4*(loss b.R*g)+g := by
  have sub : axes r.good ⊆ b.actors := fun _ h => b.incl (mem_axes.mpr (r.good_sub (mem_axes.mp h)))
  have card : r.cleanEdges.card = 4*r.good.card :=
    (card_image_of_injOn (r.inj.mono sub)).trans (card_axes _)
  have incl : r.cleanEdges ⊆ long a (threshold b.s) B :=
    (image_mono r.id sub).trans r.subset
  rw [dirty,card_sdiff_of_subset incl,card]
  have := r.good_bound h
  have := c.few
  omega

lemma gap_clear (h : r.gap i = r.gap k) (p : r.anchor i ≤ e) (q : e < r.anchor k) :
    e ∉ r.dirty := by
  intro t
  have sub : r.dirty.filter (fun v => v < r.anchor i) ⊆ r.dirty.filter (fun v => v < r.anchor k) :=
    fun _ x => mem_filter.mpr ⟨(mem_filter.mp x).1,(mem_filter.mp x).2.trans (p.trans_lt q)⟩
  have eq := eq_of_subset_of_card_le sub h.ge
  have m : e ∈ r.dirty.filter fun v => v < r.anchor k := mem_filter.mpr ⟨t,q⟩
  rw [←eq] at m
  exact p.not_gt (mem_filter.mp m).2

lemma ends_bound (S : Finset ℕ) (l : S ⊆ r.good)
    (h : ∀ i ∈ S, ∀ k ∈ S, r.gap i = r.gap k → r.anchor i < r.anchor k → False) :
    S.card ≤ r.dirty.card+1 := by
  have inj : Set.InjOn r.gap S := by
    intro i p k q t
    exact r.anchor_inj (l p) (l q) (le_antisymm (le_of_not_gt (h k q i p t.symm)) (le_of_not_gt (h i p k q t)))
  rw [←card_image_of_injOn inj]
  refine le_trans (card_le_card ?_) (card_range _).le
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact mem_range.mpr (Nat.lt_succ_of_le (card_filter_le _ _))

lemma isolated_bound (h : j ≤ 4*b.I.card+g) :
    b.I.card ≤ r.isolated.card + waste b.R*g + 2 := by
  let L := r.good.filter fun i => ¬∃ k ∈ r.good, r.gap k = r.gap i ∧ r.anchor k < r.anchor i
  let R := r.good.filter fun i => ¬∃ k ∈ r.good, r.gap k = r.gap i ∧ r.anchor i < r.anchor k
  have left : L.card ≤ r.dirty.card+1 := r.ends_bound L (filter_subset _ _)
    (fun i hi k hk d e => (mem_filter.mp hk).2 ⟨i,(mem_filter.mp hi).1,d,e⟩)
  have right : R.card ≤ r.dirty.card+1 := r.ends_bound R (filter_subset _ _)
    (fun i hi k hk d e => (mem_filter.mp hi).2 ⟨k,(mem_filter.mp hk).1,d.symm,e⟩)
  have sub : r.good ⊆ r.isolated ∪ (L ∪ R) := by
    intro i p
    by_cases l : ∃ k ∈ r.good, r.gap k = r.gap i ∧ r.anchor k < r.anchor i
    · by_cases u : ∃ k ∈ r.good, r.gap k = r.gap i ∧ r.anchor i < r.anchor k
      · obtain ⟨k,hk,d,e⟩ := l
        obtain ⟨m,hm,f,t⟩ := u
        exact mem_union_left _ (mem_filter.mpr ⟨p,k,hk,m,hm,e,t,d,f⟩)
      exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨p,u⟩))
    exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨p,l⟩))
  have z := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le L R) _))
  rw [waste,add_mul,mul_assoc]
  have := r.dirty_bound h
  have := r.good_bound h
  omega

lemma iso_sub : r.isolated ⊆ r.good := filter_subset _ _

end Reps
end ChainLengths.Gains
