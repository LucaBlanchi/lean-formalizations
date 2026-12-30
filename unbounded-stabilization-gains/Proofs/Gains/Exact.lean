module

public import Proofs.Gains.Singles

/-! Exact active masks identify labels, and splicing commutes with
discarding inactive entries. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {B j i k l e f : ℕ} {a : Trace B} {b : Board} {c : Coding b a j} {u v t : Coord}
    {z y x w X Y : Mask} {A : Label}

def Marks (c : Coding b a j) (z X : Mask) :=
  Path a z ∧ ∀ e, e ∈ X ↔ e ∈ z ∧ c.Live e

lemma Marks.sum (p : Marks c z X) (u : Coord) :
    ∑ e ∈ X, c.col e u = bit (c.lab z) u := by
  rw [←c.columns p.1]
  refine sum_subset (fun e h => ((p.2 e).mp h).1) ?_
  intro e h n
  by_contra! ne
  exact n ((p.2 _).mpr ⟨h,u,ne⟩)

lemma Marks.join (p : Marks c z X) (q : Marks c y Y)
    (l : Via a B i z) (m : Via a B i y) :
    Marks c (splice i z y) (splice i X Y) := by
  refine ⟨l.swap m,fun e => ?_⟩
  rcases lt_or_ge e i with h|h
  · rw [splice_left h,splice_left h,p.2]
  rw [splice_right h,splice_right h,q.2]

lemma Marks.zero (p : Path a z) : Marks c z ∅ ↔ c.lab z = ∅ := by
  constructor
  · intro l
    exact bit_ext (fun u => by rw [←l.sum,sum_empty,bit_empty])
  intro h
  exact ⟨p,fun e => ⟨fun h => (notMem_empty e h).elim, fun l => (c.no_live p h l.1 l.2).elim⟩⟩

def Exact (c : Coding b a j) (A : Label) (X : Mask) :=
  A ∈ b.labels ∧ ∀ z, Path a z → (c.lab z = A ↔ Marks c z X)

lemma exact_empty (c : Coding b a j) : Exact c ∅ ∅ :=
  ⟨b.zero,fun _ p => (Marks.zero p).symm⟩

namespace Reps
variable (r : Reps c)

lemma singleton (h : u.1 ∈ r.isolated) : Exact c {u} (r.single u) := by
  refine ⟨b.single _ (r.iso_axis h),fun z p => ⟨?_,?_⟩⟩
  · intro m
    obtain ⟨f,g⟩ := r.simple h ⟨p,by rw [m];exact small_of_card (b.single _ (r.iso_axis h)) (by simp)⟩ m
    exact ⟨p,fun e => ⟨fun l => ⟨f l,r.single_live h l⟩,fun l => g _ l.1 l.2⟩⟩
  intro m
  exact bit_ext fun s => (m.sum s).symm.trans (r.single_sum h s)

lemma pair (h : u.1 ∈ r.isolated) (k : v.1 ∈ r.isolated) (d : u ≠ v)
    (l : Compatible u v) : Exact c {u,v} (r.single u ∪ r.single v) := by
  have a₀ := b.pair _ (r.iso_axis h) _ (r.iso_axis k) l
  obtain ⟨x,p,m⟩ := c.pick_small a₀ ((two_small _ _).trans (by decide))
  have dis := (r.both h k d p m).2.2
  refine ⟨a₀,fun z p => ⟨?_,?_⟩⟩
  · intro m
    have q : Local c z := ⟨p,by rw [m];exact small_of_card a₀ ((two_small _ _).trans (by decide))⟩
    obtain ⟨x,y,_⟩ := r.both h k d q m
    refine ⟨p,fun e => ⟨fun t => ⟨union_subset x y t,?_⟩,
      fun t => r.combined h k d q m e t.1 t.2⟩⟩
    exact (mem_union.mp t).elim (r.single_live h) (r.single_live k)
  intro m
  exact bit_ext fun s => by rw [←m.sum,sum_union dis,r.single_sum h,r.single_sum k,bit_pair s d]

lemma distinct (h : u.1 ∈ r.isolated) (k : v.1 ∈ r.isolated)
    (d : u ≠ v) (l : Compatible u v) :
    Disjoint (r.single u) (r.single v) := by
  obtain ⟨x,p,m⟩ := c.pick_small (r.pair h k d l).1 ((two_small _ _).trans (by decide))
  exact (r.both h k d p m).2.2

end Reps
end ChainLengths.Gains
