module

public import Proofs.Gains.Representatives

/-! Mark coordinates touched by extra edges on small labels, then mark
the coordinates subtracted by their representatives. A second pass
suffices because two untouched coordinates in distinct blocks can occur
together. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {B j i e g : ℕ} {a : Trace B} {b : Board} {c : Coding b a j} {u v : Coord} {z : Mask}

def Small (b : Board) (A : Label) := b.weight A ≤ (6*b.R)*b.M

lemma small_of_card {A : Label} (h : A ∈ b.labels) (l : A.card ≤ 6) : Small b A := by
  have t : b.weight A ≤ A.card*(b.R*b.M) := by
    simpa [Board.weight,total] using sum_le_sum (s:=A) (f:=b.P) (g:=fun _ => b.R*b.M)
      (fun x hx => (b.bounds x (b.inside _ h hx)).2)
  exact t.trans ((Nat.mul_le_mul_right _ l).trans_eq (by ring))

def Used (c : Coding b a j) (e : ℕ) :=
  ∃ z, Path a z ∧ e ∈ z ∧ Small b (c.lab z)

def supp (c : Coding b a j) (e : ℕ) := (b.actors).filter fun u => c.col e u ≠ 0

lemma supp_small (h : Used c e) : (supp c e).card ≤ 12*b.R := by
  obtain ⟨z,p,h,l⟩ := h
  have sub : supp c e ⊆ c.lab (tail z e) ∪ c.lab (tail z (e+1)) := by
    intro v hv
    have ne := (mem_filter.mp hv).2
    by_contra! d
    rw [mem_union] at d
    rw [c.column p h,bit_not (not_or.mp d).1,bit_not (not_or.mp d).2,sub_self] at ne
    exact ne rfl
  have bound (i : ℕ) := b.card_bound (c.ok (p.tail i)) ((c.suffix_lighter p i).trans
    (show b.weight (c.lab z) ≤ (6*b.R)*b.M from l))
  rw [show 12*b.R=6*b.R+6*b.R by omega]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (bound e) (bound _)))

lemma supp_rep (r : Represents c u e) (h : u ∈ b.actors) : (supp c e).card ≤ b.R+1 := by
  obtain ⟨A,t,l,f⟩ := r.form
  have sub : supp c e ⊆ insert u A := by
    intro v hv
    have ne := (mem_filter.mp hv).2
    by_contra! d
    rw [mem_insert] at d
    rw [f,bit_not (by simp [(not_or.mp d).1]),bit_not (not_or.mp d).2,sub_self] at ne
    exact ne rfl
  have bound := b.card_bound t (l.le.trans (b.bounds u h).2)
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by omega))

namespace Reps
variable (r : Reps c)

def extras := long a (threshold b.s) B \ r.selected
def touched := (r.extras.filter (Used c)).biUnion (supp c)
def marked := r.touched ∪ r.touched.biUnion (fun v => supp c (r.id v))
def good := b.I \ r.marked.image Prod.fst

lemma extra_bound (h : j ≤ 4*b.I.card+g) : r.extras.card ≤ g := by
  rw [extras,card_sdiff_of_subset r.subset,r.card]
  have := b.num_actors
  have := c.few
  omega

lemma touch_bound (h : j ≤ 4*b.I.card+g) : r.touched.card ≤ g*(12*b.R) := by
  exact (card_biUnion_le_card_mul _ _ _ (fun _ hx => supp_small (mem_filter.mp hx).2)).trans
    (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (r.extra_bound h)))

lemma touch_axis (h : u ∈ r.touched) : u ∈ b.actors := by
  obtain ⟨e,_,he⟩ := mem_biUnion.mp h
  exact (mem_filter.mp he).1

def loss (R : ℕ) := 12*R*(R+2)
def waste (R : ℕ) := 9*loss R+2

lemma good_bound (h : j ≤ 4*b.I.card+g) : b.I.card ≤ r.good.card + loss b.R*g := by
  have more := card_biUnion_le_card_mul r.touched (fun v => supp c (r.id v)) (b.R+1)
    (fun _ hx => supp_rep (r.rep (r.touch_axis hx)) (r.touch_axis hx))
  have sz : r.marked.card ≤ r.touched.card + r.touched.card*(b.R+1) :=
    (card_union_le _ _).trans (Nat.add_le_add_left more _)
  have touch := r.touch_bound h
  have mark : r.marked.card ≤ loss b.R*g := by
    refine sz.trans ((Nat.add_le_add touch (Nat.mul_le_mul_right _ touch)).trans_eq ?_)
    unfold loss;ring
  have e := card_le_card_sdiff_add_card (s:=b.I) (t:=r.marked.image Prod.fst)
  have := card_image_le (s:=r.marked) (f:=Prod.fst)
  unfold good
  omega

lemma good_sub : r.good ⊆ b.I := sdiff_subset

lemma clean (h : u.1 ∈ r.good) : u ∉ r.marked := by
  exact fun l => (mem_sdiff.mp h).2 (mem_image_of_mem _ l)

lemma untouched (h : u.1 ∈ r.good) : u ∉ r.touched :=
  fun l => r.clean h (mem_union_left _ l)

lemma outside_zero (h : u ∈ b.actors) (t : u ∉ r.touched)
    (p : Path a z) (l : Small b (c.lab z)) (he : e ∈ z) (ne : e ∉ r.selected) :
    c.col e u = 0 := by
  by_contra! d
  have f := c.live_long p he ⟨u,d⟩
  exact t (mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_sdiff.mpr ⟨f,ne⟩,z,p,he,l⟩,mem_filter.mpr ⟨h,d⟩⟩)

end Reps
end ChainLengths.Gains
