module

public import Proofs.Gains.Linear

/-! The first active edge on a singleton path represents that coordinate.
Its unique positive entry identifies the representative injectively. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {B j i e : ℕ} {a : Trace B} {b : Board} {c : Coding b a j} {u v : Coord} {z : Mask}

structure Represents (c : Coding b a j) (u : Coord) (e : ℕ) : Prop where
  long : e ∈ Gains.long a (threshold b.s) B
  form : ∃ A ∈ b.labels, b.weight A < b.P u ∧ ∀ v, c.col e v = bit {u} v - bit A v

lemma Coding.pick (c : Coding b a j) (h : u ∈ b.actors) : ∃ e, Represents c u e := by
  obtain ⟨z,p,l⟩ := c.onto (b.single _ h)
  have ex : ∃ i, c.lab (tail z i) ≠ {u} := by
    have eq : tail z B = ∅ := by
      exact eq_empty_of_forall_notMem fun e he =>
        (p.lt (mem_tail.mp he).1).not_ge (mem_tail.mp he).2
    exact ⟨B,by rw [eq,c.empty];simp⟩
  have n := Nat.find_spec ex
  cases eq : Nat.find ex with
  | zero => rw [eq] at n;simp [tail,l] at n
  | succ i =>
    have t : c.lab (tail z i) = {u} := not_not.mp (Nat.find_min ex (show i < Nat.find ex by omega))
    rw [eq] at n
    have hz : i ∈ z := by
      by_contra! h
      rw [tail_same h] at t
      exact n t
    have d : c.active z i := fun e => n (e.symm.trans t)
    have w := ((c.step p hz).resolve_left (fun f => d f.1)).1
    rw [t,Board.weight,total_single] at w
    exact ⟨i,c.live_long p hz ((c.live p hz).mpr d),
      c.lab (tail z (i+1)),c.ok (p.tail _),w,fun v => by rw [c.column p hz,t]⟩

lemma lighter_missing {A : Label} (h : b.weight A < b.P u) : u ∉ A := by
  intro t
  exact h.not_ge (single_le_sum (f:=b.P) (fun _ _ => Nat.zero_le _) t)

lemma Represents.one (r : Represents c u e) : c.col e u = 1 := by
  obtain ⟨A,_,h,f⟩ := r.form
  rw [f,bit_not (lighter_missing h),bit_mem (mem_singleton_self _),sub_zero]

lemma Represents.nonpos (r : Represents c u e) (h : v ≠ u) : c.col e v ≤ 0 := by
  obtain ⟨A,_,_,f⟩ := r.form
  rw [f,bit_not (by simpa using h)]
  exact sub_nonpos.mpr (bit_bounds _ _).1

lemma Represents.lt (r : Represents c u e) (h : c.col e v < 0) : b.P v < b.P u := by
  obtain ⟨A,_,t,f⟩ := r.form
  have h' : v ∈ A := by
    by_contra! n
    rw [f,bit_not n,sub_zero] at h
    exact h.not_ge (bit_bounds _ _).1
  exact lt_of_le_of_lt (single_le_sum (f:=b.P) (fun _ _ => Nat.zero_le _) h') t

structure Reps (c : Coding b a j) where
  id : Coord → ℕ
  rep : ∀ {u}, u ∈ b.actors → Represents c u (id u)

lemma reps (c : Coding b a j) : Nonempty (Reps c) := by
  have ex (u : Coord) : ∃ e, u ∈ b.actors → Represents c u e := by
    by_cases h : u ∈ b.actors
    · obtain ⟨e,he⟩ := c.pick h
      exact ⟨e,fun _ => he⟩
    exact ⟨0,fun t => (h t).elim⟩
  choose r h using ex
  exact ⟨r,fun t => h _ t⟩

namespace Reps
variable (r : Reps c)

def selected := (b.actors).image r.id

lemma inj : Set.InjOn r.id (b.actors) := by
  intro u h v t e
  by_contra! d
  have x := (r.rep h).one
  rw [e] at x
  have := (r.rep t).nonpos d
  omega

lemma subset : r.selected ⊆ long a (threshold b.s) B := by
  intro e he
  obtain ⟨u,h,rfl⟩ := mem_image.mp he
  exact (r.rep h).long

lemma card : r.selected.card = b.actors.card := card_image_of_injOn r.inj

lemma live (h : u ∈ b.actors) : c.Live (r.id u) := ⟨u,by rw [(r.rep h).one];decide⟩

end Reps

lemma Coding.lower (c : Coding b a j) : b.actors.card ≤ j := by
  obtain ⟨r⟩ := reps c
  rw [←r.card]
  exact (card_le_card r.subset).trans c.few

end ChainLengths.Gains
