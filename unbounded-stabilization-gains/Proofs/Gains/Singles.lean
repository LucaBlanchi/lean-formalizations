module

public import Proofs.Gains.Pure

/-! Canonical masks of singleton labels. Any path for a compatible
pair contains both masks, disjointly. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {B j i k l e f : ℕ} {a : Trace B} {b : Board} {c : Coding b a j} {u v t : Coord}
    {z y x w : Mask}

def onePath (c : Coding b a j) (u : Coord) :=
  if h : u ∈ b.actors then (c.pick_small (b.single _ h) (by simp)).choose else ∅

lemma unit_spec (c : Coding b a j) (h : u ∈ b.actors) :
    Local c (onePath c u) ∧ c.lab (onePath c u) = {u} := by
  rw [onePath,dite_eq_left h]
  exact (c.pick_small (b.single _ h) (by simp)).choose_spec

lemma bit_pair (t : Coord) (d : u ≠ v) : bit {u,v} t = bit {u} t + bit {v} t := by
  by_cases e : t = u
  · subst t;simp [bit,d]
  simp [bit,e]

namespace Reps
variable (r : Reps c)

def single (u : Coord) := r.mask u.1 (onePath c u)

lemma iso_axis (h : u.1 ∈ r.isolated) : u ∈ b.actors := r.axis (r.iso_sub h) rfl

lemma self (h : u.1 ∈ r.isolated) : r.id u ∈ r.single u := by
  obtain ⟨p,m⟩ := unit_spec c (r.iso_axis h)
  exact mem_inter.mpr ⟨r.has (r.iso_sub h) p (by simp [m]),r.in_group _⟩

lemma single_sum (h : u.1 ∈ r.isolated) (s : Coord) :
    ∑ e ∈ r.single u, c.col e s = bit {u} s := by
  obtain ⟨p,m⟩ := unit_spec c (r.iso_axis h)
  exact r.pure h p m s

lemma single_live (h : u.1 ∈ r.isolated) (p : e ∈ r.single u) : c.Live e := by
  obtain ⟨w,_,v,rfl⟩ := r.group_of (r.iso_sub h) (mem_inter.mp p).2
  exact r.live v

lemma single_eq (h : u.1 ∈ r.isolated) (p : Local c x) (m : c.lab x = {u}) :
    r.mask u.1 x = r.single u := by
  obtain ⟨q,n⟩ := unit_spec c (r.iso_axis h)
  exact r.same (r.iso_sub h) p q (by simp [m,n])

lemma both_local (h : u.1 ∈ r.isolated) (k : v.1 ∈ r.isolated)
    (_eq : v.1 = u.1) (d : u ≠ v) (p : Local c x) (m : c.lab x = {u,v}) :
    r.single u ⊆ x ∧ Disjoint (r.single u) (r.single v) := by
  obtain ⟨q,n⟩ := unit_spec c (r.iso_axis h)
  obtain ⟨t,l⟩ := unit_spec c (r.iso_axis k)
  have f := r.linear (r.iso_sub h) q t p (local_empty c)
    (fun s _ => by rw [m,n,l,c.empty,bit_empty,add_zero,bit_pair s d])
  have step (e : ℕ) (g : e ∈ r.single u) : e ∈ x ∧ e ∉ onePath c v := by
    obtain ⟨y,z⟩ := mem_inter.mp g
    obtain ⟨w,a,_,rfl⟩ := r.group_of (r.iso_sub h) z
    have e := f w a
    rw [mark_one.mpr y,mark_zero.mpr (notMem_empty _)] at e
    have := mark_bounds (onePath c v) (r.id w)
    have := mark_bounds x (r.id w)
    exact ⟨mark_one.mp (by omega),mark_zero.mp (by omega)⟩
  exact ⟨fun _ h => (step _ h).1,disjoint_left.mpr fun _ h u => (step _ h).2 (mem_inter.mp u).1⟩

lemma both (h : u.1 ∈ r.isolated) (k : v.1 ∈ r.isolated)
    (d : u ≠ v) (p : Local c x) (m : c.lab x = {u,v}) :
    r.single u ⊆ x ∧ r.single v ⊆ x ∧ Disjoint (r.single u) (r.single v) := by
  by_cases eq : v.1 = u.1
  · obtain ⟨a,g⟩ := r.both_local h k eq d p m
    exact ⟨a,(r.both_local k h eq.symm d.symm p (by rw [m,pair_comm])).1,g⟩
  obtain ⟨q,n⟩ := unit_spec c (r.iso_axis h)
  obtain ⟨t,l⟩ := unit_spec c (r.iso_axis k)
  have a : r.single u = r.mask u.1 x := r.same (r.iso_sub h) q p (by
    intro w hw
    have ne : w ≠ v := fun f => eq ((congrArg Prod.fst f.symm).trans hw)
    simp [m,n,ne])
  have b : r.single v = r.mask v.1 x := r.same (r.iso_sub k) t p (by
    intro w hw
    have ne : w ≠ u := fun f => eq (hw.symm.trans (congrArg Prod.fst f))
    simp [m,l,ne])
  rw [a,b]
  exact ⟨inter_subset_left,inter_subset_left,Disjoint.mono inter_subset_right inter_subset_right
    (r.group_disjoint (r.iso_sub h) (r.iso_sub k) (Ne.symm eq))⟩

lemma combined (h : u.1 ∈ r.isolated) (k : v.1 ∈ r.isolated)
    (d : u ≠ v) (p : Local c x) (m : c.lab x = {u,v}) :
    ∀ e ∈ x, c.Live e → e ∈ r.single u ∪ r.single v := by
  obtain ⟨g,f,a⟩ := r.both h k d p m
  refine c.exhausted p.1 (union_subset g f) (fun s => ?_)
  rw [sum_union a,r.single_sum h,r.single_sum k,m,bit_pair s d]

lemma simple (h : u.1 ∈ r.isolated) (p : Local c x) (m : c.lab x = {u}) :
    r.single u ⊆ x ∧ ∀ e ∈ x, c.Live e → e ∈ r.single u := by
  rw [←r.single_eq h p m]
  exact ⟨inter_subset_left,r.pure_edges h p m⟩

end Reps
end ChainLengths.Gains
