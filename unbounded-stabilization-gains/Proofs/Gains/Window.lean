module

public import Proofs.Gains.Isolate

/-! Switch only the portion of a path between two fixed anchors.
The label changes by one specified singleton. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {B j i k l e f : ℕ} {a : Trace B} {b : Board} {c : Coding b a j} {u v t : Coord}
    {z y x w : Mask}

namespace Reps
variable (r : Reps c)

lemma window_label (h : u.1 ∈ r.good) (d : u.1 ≠ v.1) (g : u.1 ≠ t.1)
    (p : Local c z) (q : Local c y) (m : c.lab z = {u,v,t}) (n : c.lab y = {v,t})
    (l : Via a B i z) (l' : Via a B i y)
    (hit : r.id u ∈ splice i z y) :
    Local c (splice i z y) ∧ c.lab (splice i z y) = {u,v,t} := by
  have eq := c.swap p.1 q.1 l l'
  have localZ := (eq.locals (l.swap l') (l'.swap l) (by
    rw [m,n]
    exact (card_union_le _ _).trans ((Nat.add_le_add (three_small _ _ _)
      (two_small _ _)).trans (by decide)))).1
  refine ⟨localZ,?_⟩
  rw [m,n] at eq
  rcases eq.either with p|p
  · exact p
  have empty := r.blank h localZ (by
    intro w hw
    rw [p,mem_insert,mem_singleton]
    rintro (e|e)
    · exact d (hw.symm.trans (congrArg Prod.fst e))
    exact g (hw.symm.trans (congrArg Prod.fst e)))
  have mem : r.id u ∈ r.mask u.1 (splice i z y) := mem_inter.mpr ⟨hit,r.in_group _⟩
  rw [empty] at mem;simp at mem

lemma window (h : u.1 ∈ r.good) (k₀ : v.1 ∈ r.good) (l₀ : t.1 ∈ r.good)
    (k₁ : r.id v < r.id u) (l₁ : r.id u < r.id t)
    (d : u.1 ≠ v.1) (g : u.1 ≠ t.1)
    (p : Local c z) (q : Local c y) (m : c.lab z = {u,v,t}) (n : c.lab y = {v,t}) :
    ∃ Z, Local c Z ∧ c.lab Z = {u,v,t} ∧
      ∀ e, (e ∈ Z ↔ if r.id v < e ∧ e ≤ r.id t then e ∈ z else e ∈ y) := by
  have x := r.has k₀ p (by simp [m])
  have x' := r.has k₀ q (by simp [n])
  have hit := r.has h p (by simp [m])
  let W := splice (r.id v+1) y z
  have hW : r.id u ∈ W := (splice_right k₁).mpr hit
  have eq := c.swap q.1 p.1 (q.1.through x') (p.1.through x)
  have f : Exchange (c.lab z) (c.lab y) (c.lab W) (c.lab (splice (r.id v+1) z y)) :=
    fun u => by rw [add_comm];exact eq u
  have loc := (f.locals ((q.1.through x').swap (p.1.through x))
    ((p.1.through x).swap (q.1.through x')) (by
      rw [m,n];exact (card_union_le _ _).trans ((Nat.add_le_add (three_small _ _ _)
        (two_small _ _)).trans (by decide)))).1
  rw [m,n] at f
  have mw : c.lab W = {u,v,t} := by
    rcases f.either with w|w
    · exact w
    have empty := r.blank h loc (by
      intro b hb
      rw [w,mem_insert,mem_singleton]
      rintro (e|e)
      · exact d (hb.symm.trans (congrArg Prod.fst e))
      exact g (hb.symm.trans (congrArg Prod.fst e)))
    have mem : r.id u ∈ r.mask u.1 W := mem_inter.mpr ⟨hW,r.in_group _⟩
    rw [empty] at mem;simp at mem
  have t₁ := r.has l₀ loc (by simp [mw])
  have t₂ := r.has l₀ q (by simp [n])
  obtain ⟨a₁,a₂⟩ := r.window_label h d g loc q mw n (loc.1.through t₁) (q.1.through t₂)
    ((splice_left (by omega : r.id u < r.id t+1)).mpr hW)
  refine ⟨_,a₁,a₂,fun e => ?_⟩
  by_cases le : e ≤ r.id t
  · rw [splice_left (show e < r.id t+1 by omega)]
    by_cases ge : r.id v < e
    · rw [splice_right ge,ite_eq_left ⟨ge,le⟩]
    rw [splice_left (show e < r.id v+1 by omega),ite_eq_right (fun h => ge h.1)]
  rw [splice_right (show r.id t+1 ≤ e by omega),ite_eq_right (fun h => le h.2)]

end Reps
end ChainLengths.Gains
