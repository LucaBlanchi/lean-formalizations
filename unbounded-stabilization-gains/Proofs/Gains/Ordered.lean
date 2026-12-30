module

public import Proofs.Gains.Order
import Mathlib.Tactic.FinCases

/-! The representative targets of different clean factors form
disjoint intervals in the trace order. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {B j i k e f : ℕ} {a : Trace B} {b : Board} {c : Coding b a j} {u v t : Coord}

namespace Reps
variable (r : Reps c)

def anchor (i : ℕ) := r.id (i,0)

lemma side_pair (h : i ∈ r.good) (l : t.1 ∈ r.good) (d : i ≠ t.1)
    (u v : Fin 4) (m : ¬ Adj u v) (n : ¬ Adj v u) (ne : u ≠ v) :
    r.id (i,u) < r.id t ↔ r.id (i,v) < r.id t := by
  have a : r.id (i,u) ≠ r.id t := r.id_ne h l d
  have b : r.id (i,v) ≠ r.id t := r.id_ne h l d
  constructor
  · intro p
    by_contra! e
    exact r.no_between (u:=(i,u)) (v:=(i,v)) h l d rfl (by simpa [Compatible] using m)
      (by simp [ne]) p (by omega)
  intro p
  by_contra! e
  exact r.no_between (u:=(i,v)) (v:=(i,u)) h l d rfl (by simpa [Compatible] using n)
    (by simp [Ne.symm ne]) p (by omega)

lemma side (h : u.1 ∈ r.good) (l : t.1 ∈ r.good) (d : u.1 ≠ t.1) :
    r.id u < r.id t ↔ r.anchor u.1 < r.id t := by
  rcases u with ⟨i,u⟩
  have e := r.side_pair (i:=i) h l d 2 0 (by simp [Adj]) (by simp [Adj]) (by decide)
  have f := r.side_pair (i:=i) h l d 3 2 (by simp [Adj]) (by simp [Adj]) (by decide)
  have g := r.side_pair (i:=i) h l d 1 3 (by simp [Adj]) (by simp [Adj]) (by decide)
  fin_cases u
  · exact Iff.rfl
  · exact g.trans (f.trans e)
  · exact e
  exact f.trans e

lemma ordered (h : u.1 ∈ r.good) (l : v.1 ∈ r.good)
    (d : r.anchor u.1 < r.anchor v.1) : r.id u < r.id v := by
  have ne : u.1 ≠ v.1 := fun e => d.ne (congrArg _ e)
  rw [r.side h l ne]
  have e : r.anchor u.1 ≠ r.id v := r.id_ne (u:=(u.1,0)) h l ne
  by_contra! t
  exact d.not_ge (((r.side (t:=(u.1,0)) l h ne.symm).mp (by exact lt_of_le_of_ne t e.symm))).le

lemma anchor_inj : Set.InjOn r.anchor r.good := by
  intro i h k l e
  by_contra! d
  exact r.id_ne (u:=(i,0)) (v:=(k,0)) h l d e

lemma ordered_group (h : i ∈ r.good) (l : k ∈ r.good)
    (d : r.anchor i < r.anchor k) (p : e ∈ r.group i) (q : f ∈ r.group k) : e < f := by
  obtain ⟨u,rfl,_,rfl⟩ := r.group_of h p
  obtain ⟨v,rfl,_,rfl⟩ := r.group_of l q
  exact r.ordered h l d

lemma anchor_mem (i : ℕ) : r.anchor i ∈ r.group i := r.in_group (i,0)

end Reps
end ChainLengths.Gains
