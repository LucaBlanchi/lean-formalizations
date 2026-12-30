module

public import Proofs.Gains.Block

/-! Label exchange. Shared coordinates persist under splicing. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {B j i e : ℕ} {a : Trace B} {b : Board} {c : Coding b a j} {u v t : Coord} {z y x w : Mask}
    {A D E F : Label}

def Exchange (A D E F : Label) := ∀ u, bit A u + bit D u = bit E u + bit F u

lemma Exchange.keep (h : Exchange A D E F) (e : u ∈ A) (f : u ∈ D) : u ∈ E := by
  have g := h u
  rw [bit_mem e,bit_mem f] at g
  exact bit_one.mp (by have := bit_bounds F u;have := bit_bounds E u;omega)

lemma Exchange.sub (h : Exchange A D E F) : E ⊆ A ∪ D := by
  intro u e
  have g := h u
  by_contra! n
  rw [mem_union] at n
  rw [bit_not (not_or.mp n).1,bit_not (not_or.mp n).2,bit_mem e] at g
  have := bit_bounds F u;omega

lemma Exchange.reverse (h : Exchange A D E F) : Exchange E F A D := fun _ => (h _).symm

lemma Exchange.other (h : Exchange A D E F) : Exchange A D F E := fun u => by rw [h u,add_comm]

lemma Exchange.either (h : Exchange (insert u A) A E F) : E = insert u A ∨ E = A := by
  have l : A ⊆ E := fun _ e => h.keep (mem_insert_of_mem e) e
  have t := h.sub
  rw [union_eq_left.mpr (subset_insert _ _)] at t
  by_cases r : u ∈ E
  · exact .inl (Subset.antisymm t (insert_subset r l))
  exact .inr (Subset.antisymm (fun _ m => (mem_insert.mp (t m)).resolve_left (by rintro rfl;exact r m)) l)

lemma Exchange.fixed (h : Exchange (insert u A) A E F) (e : u ∈ E) : E = insert u A := by
  rcases h.either with r|r
  · exact r
  rw [r] at e ⊢
  exact (insert_eq_of_mem e).symm

lemma Exchange.locals (h : Exchange (c.lab z) (c.lab y) (c.lab x) (c.lab w))
    (p : Path a x) (q : Path a w) (l : (c.lab z ∪ c.lab y).card ≤ 6) :
    Local c x ∧ Local c w := by
  exact ⟨⟨p,small_of_card (c.ok p) ((card_le_card h.sub).trans l)⟩,
    ⟨q,small_of_card (c.ok q) ((card_le_card h.other.sub).trans l)⟩⟩

lemma Coding.swap (c : Coding b a j) (p : Path a z) (q : Path a y)
    (l : Via a B i z) (m : Via a B i y) :
    Exchange (c.lab z) (c.lab y) (c.lab (splice i z y)) (c.lab (splice i y z)) :=
  c.exchange p q (l.swap m) (m.swap l) (splice_dist a i z y).symm

lemma Coding.through (c : Coding b a j) (p : Path a z) (q : Path a y)
    (l : e ∈ z) (m : e ∈ y) :
    Exchange (c.lab z) (c.lab y) (c.lab (splice (e+1) z y)) (c.lab (splice (e+1) y z)) :=
  c.swap p q (p.through l) (q.through m)

lemma two_small (u v : Coord) : ({u,v} : Label).card ≤ 2 :=
  (card_insert_le _ _).trans (by simp)

lemma three_small (u v w : Coord) : ({u,v,w} : Label).card ≤ 3 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (two_small _ _) 1)

lemma Coding.pick_small (c : Coding b a j) (h : A ∈ b.labels) (l : A.card ≤ 6) :
    ∃ z, Local c z ∧ c.lab z = A := by
  obtain ⟨z,p,e⟩ := c.onto h
  exact ⟨z,⟨p,by rw [e];exact small_of_card h l⟩,e⟩

lemma Reps.has (r : Reps c) (l : u.1 ∈ r.good) (p : Local c z) (h : u ∈ c.lab z) : r.id u ∈ z :=
  r.forced (r.axis l rfl) (r.untouched l) p h

end ChainLengths.Gains
