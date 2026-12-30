module

public import Proofs.Gains.Occupation
import Mathlib.Tactic.Linarith

/-! Each singleton occupies almost its full parameter width. Two
singletons in the same factor cannot lie on opposite sides of a safe
instant where both leave the clock free. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {B j i k l e f t x y : ℕ} {a : Trace B} {b : Board} {c : Coding b a j} {u v : Coord}

namespace Reps
variable (r : Reps c)

def points (u : Coord) := occupied a (r.single u) ∩ safe a (2*radius b.s)

lemma points_sub (u : Coord) : r.points u ⊆ range (a.t B) :=
  inter_subset_right.trans sdiff_subset

lemma width (h : u.1 ∈ r.isolated) :
    b.P u ≤ (r.points u).card + (B*4+1)*radius b.s := by
  obtain ⟨p,m⟩ := unit_spec c (r.iso_axis h)
  obtain ⟨sub,live⟩ := r.simple h p m
  have bnd := c.active_dist p.1 sub live
  rw [m,Board.weight,total_single,←occupied_card p.1 sub] at bnd
  have keep : r.points u = occupied a (r.single u) \ hazards a (2*radius b.s) := by
    ext t
    simp only [points,safe,mem_inter,mem_sdiff]
    exact ⟨fun d => ⟨d.1,d.2.2⟩,fun d => ⟨d.1,occupied_bound p.1 sub d.1,d.2⟩⟩
  have eq := card_le_card_sdiff_add_card (s:=occupied a (r.single u)) (t:=hazards a (2*radius b.s))
  rw [←keep] at eq
  linarith only [bnd,eq,hazard_card a (2*radius b.s)]

lemma disjoint (h : u.1 ∈ r.isolated) (k : v.1 ∈ r.isolated)
    (d : u ≠ v) (g : Compatible u v) : Disjoint (r.points u) (r.points v) := by
  obtain ⟨z,p,m⟩ := c.pick_small (r.pair h k d g).1 ((two_small _ _).trans (by decide))
  obtain ⟨l,t,y⟩ := r.both h k d p m
  exact Disjoint.mono inter_subset_left inter_subset_left (occupied_disjoint p.1 l t y)

lemma side_of_point (h : u.1 ∈ r.isolated) (ht : t ∈ safe a (2*radius b.s))
    (l : t ∉ r.points u) (p : x ∈ r.points u)
    (lo : a.t i ≤ t) (hi : t < a.t (i+1)) (bound : i < B) :
    x < t ∧ r.id u < i ∨ t < x ∧ i ≤ r.id u := by
  have via : Through c i (r.single u) := through_cut ht lo hi bound
    (fun e => l (mem_inter.mpr ⟨e,ht⟩))
  have nil : Through c i ∅ := through_cut ht lo hi bound (by simp)
  have pick := mem_occupied.mp (mem_inter.mp p).1
  obtain ⟨e,he,src',dst'⟩ := pick
  have ne : t ≠ x := fun eq => l (eq.symm ▸ p)
  rcases no_split (r.singleton h) via nil with left|right
  · have m : dst a e ≤ t := (a.mono (left e he) bound.le).trans lo
    exact .inl ⟨dst'.trans_le m,left _ (r.self h)⟩
  have g : e < B := (unit_spec c (r.iso_axis h)).1.1.lt (mem_inter.mp he).1
  have up : t < dst a e := hi.trans_le (a.mono (Nat.succ_le_succ (right _ he)) g)
  have low : t < src a e := by
    by_contra! no
    exact l (mem_inter.mpr ⟨mem_occupied.mpr ⟨e,he,no,up⟩,ht⟩)
  exact .inr ⟨low.trans_le src',right _ (r.self h)⟩

lemma inseparable (h : u.1 ∈ r.isolated) (same : u.1 = v.1)
    (d : u ≠ v) (ht : t ∈ safe a (2*radius b.s))
    (l : t ∉ r.points u) (k : t ∉ r.points v)
    (p : x ∈ r.points u) (q : y ∈ r.points v) : x < t ∧ y < t ∨ t < x ∧ t < y := by
  obtain ⟨i,r₀,lo,hi⟩ := rank_cut (mem_range.mp (mem_sdiff.mp ht).1)
  have hv : v.1 ∈ r.isolated := same ▸ h
  have left : Through c i (r.single u) := through_cut ht lo hi r₀
    (fun e => l (mem_inter.mpr ⟨e,ht⟩))
  have right : Through c i (r.single v) := through_cut ht lo hi r₀
    (fun e => k (mem_inter.mpr ⟨e,ht⟩))
  have nil : Through c i ∅ := through_cut ht lo hi r₀ (by simp)
  have both : Through c i (r.single u ∪ r.single v) := by
    refine through_cut ht lo hi r₀ ?_
    intro z
    obtain ⟨e,he,hx⟩ := mem_occupied.mp z
    rcases mem_union.mp he with g|g
    · exact l (mem_inter.mpr ⟨mem_occupied.mpr ⟨e,g,hx⟩,ht⟩)
    exact k (mem_inter.mpr ⟨mem_occupied.mpr ⟨e,g,hx⟩,ht⟩)
  have f := barrier r h same d left right both nil
  rw [union_comm] at both
  have g := barrier r hv same.symm d.symm right left both nil
  have u₀ := r.side_of_point h ht l p lo hi r₀
  have v₀ := r.side_of_point hv ht k q lo hi r₀
  by_cases a : r.id u < i
  · have := lt_of_not_ge (f a);omega
  have := le_of_not_gt (fun b => g b (le_of_not_gt a));omega

end Reps
end ChainLengths.Gains
