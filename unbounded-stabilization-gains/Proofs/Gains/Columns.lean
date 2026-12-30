module

public import Proofs.Gains.Assignment
import Mathlib.Tactic.Linarith

/-! Suffix labels define one column for each edge. Adding columns
recovers the label and every active column strictly increases its weight. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset

variable {B j i e : ℕ} {a : Trace B} {b : Board} {z y : Mask}

lemma tail_succ (h : e ∈ z) : tail z e = insert e (tail z (e+1)) := by
  ext i
  simp only [mem_tail,mem_insert]
  by_cases eq : i = e
  · subst i;simp [h]
  exact ⟨fun p => Or.inr ⟨p.1,by omega⟩,fun p => ⟨(p.resolve_left eq).1,by omega⟩⟩

lemma tail_same (h : e ∉ z) : tail z e = tail z (e+1) := by
  ext i
  simp only [mem_tail]
  constructor
  · rintro ⟨p,q⟩
    exact ⟨p,lt_of_le_of_ne q (fun k => h (k.symm ▸ p))⟩
  exact fun p => ⟨p.1,le_of_lt p.2⟩

lemma dist_step (a : Trace B) (h : e ∈ z) :
    dist a (tail z e) = a.q e + dist a (tail z (e+1)) := by
  rw [tail_succ h,dist,sum_insert (by simp)];rfl

lemma dist_tail (a : Trace B) (z : Mask) (i : ℕ) :
    dist a (tail z i) ≤ dist a z :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

namespace Coding
variable (c : Coding b a j)

def active (c : Coding b a j) (z : Mask) (e : ℕ) := c.lab (tail z e) ≠ c.lab (tail z (e+1))

lemma step (p : Path a z) (h : e ∈ z) :
    (c.lab (tail z e) = c.lab (tail z (e+1)) ∧ a.q e ≤ 2*radius b.s) ∨
    (b.weight (c.lab (tail z (e+1))) < b.weight (c.lab (tail z e)) ∧ threshold b.s < a.q e) := by
  obtain ⟨l,r⟩ := c.close (p.tail e)
  obtain ⟨x,y⟩ := c.close (p.tail (e+1))
  have d := dist_step a h
  by_cases eq : c.lab (tail z e) = c.lab (tail z (e+1))
  · rw [eq] at l r
    exact Or.inl ⟨eq,by omega⟩
  have large : 4*radius b.s < b.weight (c.lab (tail z e)) - b.weight (c.lab (tail z (e+1))) := by
    by_contra! hu
    exact eq (b.eq (c.ok (p.tail _)) (c.ok (p.tail _)) (by omega) (by omega))
  have th : threshold b.s ≤ radius b.s := by
    unfold threshold radius;linarith [Nat.zero_le (2^(6*b.s))]
  exact Or.inr ⟨by omega,by omega⟩

lemma suffix_lighter (p : Path a z) (i : ℕ) :
    b.weight (c.lab (tail z i)) ≤ b.weight (c.lab z) := by
  induction i with
  | zero => simp [tail]
  | succ i ih =>
    by_cases h : i ∈ z
    · rcases c.step p h with t|t
      · rwa [←t.1]
      exact t.1.le.trans ih
    rwa [←tail_same h]

open scoped Classical

def chosen (a : Trace B) (e : ℕ) :=
  if h : ∃ z, Path a z ∧ e ∈ z then h.choose else ∅

lemma chosen_walk (p : Path a z) (h : e ∈ z) :
    Path a (chosen a e) ∧ e ∈ chosen a e := by
  have ex : ∃ z, Path a z ∧ e ∈ z := ⟨z,p,h⟩
  rw [chosen,dite_eq_left ex]
  exact ex.choose_spec

def col (e : ℕ) (u : Coord) :=
  bit (c.lab (tail (chosen a e) e)) u - bit (c.lab (tail (chosen a e) (e+1))) u

def Live (e : ℕ) := ∃ u, c.col e u ≠ 0

lemma column (p : Path a z) (h : e ∈ z) (u : Coord) :
    c.col e u = bit (c.lab (tail z e)) u - bit (c.lab (tail z (e+1))) u := by
  obtain ⟨q,f⟩ := chosen_walk p h
  have t := c.exchange (q.tail e) (p.tail (e+1)) (p.tail e) (q.tail (e+1))
    (by rw [dist_step a f,dist_step a h];omega) u
  unfold col;omega

lemma live (p : Path a z) (h : e ∈ z) : c.Live e ↔ c.active z e := by
  constructor
  · rintro ⟨u,l⟩ eq
    rw [c.column p h,eq,sub_self] at l
    exact l rfl
  intro t
  by_contra! ne
  apply t
  apply bit_ext
  intro u
  exact sub_eq_zero.mp ((c.column p h u).symm.trans (by
    by_contra h';exact ne ⟨u,h'⟩))

lemma live_long (p : Path a z) (h : e ∈ z) (t : c.Live e) :
    e ∈ long a (threshold b.s) B := by
  exact mem_long.mpr ⟨p.lt h,((c.step p h).resolve_left fun x => (c.live p h).mp t x.1).2⟩

lemma dead_short (p : Path a z) (h : e ∈ z) (t : ¬ c.Live e) : a.q e ≤ 2*radius b.s := by
  have eq : ¬ c.active z e := mt (c.live p h).mpr t
  unfold active at eq
  push Not at eq
  have l := (c.close (p.tail e)).1
  have r := (c.close (p.tail (e+1))).2
  rw [eq,dist_step a h] at l
  omega

end Coding
end ChainLengths.Gains
