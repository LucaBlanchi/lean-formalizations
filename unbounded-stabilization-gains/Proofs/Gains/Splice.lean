module

public import Proofs.Gains.Weights

/-! Exchange paths at a common rank. A right edge used in both paths
provides such a rank, as does a gap of the clock crossed by neither. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset

variable {B i j e f k m s n T : ℕ} {a : Trace B} {z y : Mask}

def splice (i : ℕ) (z y : Mask) := head z i ∪ tail y i

@[simp] lemma mem_splice : e ∈ splice i z y ↔ e ∈ z ∧ e < i ∨ e ∈ y ∧ i ≤ e := by
  simp [splice]

lemma splice_left (h : e < i) : e ∈ splice i z y ↔ e ∈ z := by simp [h,h.not_ge]

lemma splice_right (h : i ≤ e) : e ∈ splice i z y ↔ e ∈ y := by simp [h,h.not_gt]

lemma splice_twice (i : ℕ) (z y : Mask) :
    splice i (splice i z y) (splice i y z) = z := by
  ext e
  rcases lt_or_ge e i with h|h
  · rw [splice_left h,splice_left h]
  rw [splice_right h,splice_right h]

lemma splice_dist (a : Trace B) (i : ℕ) (z y : Mask) :
    dist a (splice i z y) + dist a (splice i y z) = dist a z + dist a y := by
  have eq (z y : Mask) : dist a (splice i z y) = dist a (head z i) + dist a (tail y i) := by
    refine sum_union (disjoint_left.mpr ?_)
    intro e h l
    exact (mem_head.mp h).2.not_ge (mem_tail.mp l).2
  have self (z : Mask) : splice i z z = z := by
    ext e
    rcases lt_or_ge e i with h|h
    · exact splice_left h
    exact splice_right h
  have x := eq z z
  have y' := eq y y
  rw [self] at x y'
  rw [eq,eq];omega

structure Via (a : Trace B) (k i : ℕ) (z : Mask) : Prop where
  lower : Walk a i (head z i)
  upper : ∀ y, Walk a i y → Walk a k (splice i y z)

lemma Walk.via (w : Walk a i z) : Via a i i z := by
  have sub : head z i = z := filter_true_of_mem fun _ h => w.lt h
  refine ⟨sub.symm ▸ w,fun y v => ?_⟩
  have e : splice i y z = y := by
    ext j
    rcases lt_or_ge j i with h|h
    · exact splice_left h
    rw [splice_right h]
    simp [w.avoid h,v.avoid h]
  rwa [e]

lemma Via.swap (f : Via a k i z) (g : Via a k i y) : Walk a k (splice i z y) := by
  have h : splice i (head z i) y = splice i z y := by
    ext j;simp
  rw [←h]
  exact g.upper _ f.lower

lemma Via.left (h : j < B) (v : Via a (a.u j) i z) : Via a (j+1) i z :=
  ⟨v.lower,fun _ w => .left h (v.upper _ w)⟩

lemma Via.right (h : j < B) (l : i ≤ j) (v : Via a (a.v j) i z) :
    Via a (j+1) i (insert j z) := by
  have sub : head (insert j z) i = head z i := by simp [head,filter_insert,l.not_gt]
  refine ⟨by rw [sub];exact v.lower,fun y w => ?_⟩
  rw [splice,tail_insert _ l,union_insert]
  exact Walk.right h (v.upper y w)

lemma Walk.through (w : Walk a i z) (h : e ∈ z) : Via a i (e+1) z := by
  induction w with
  | start => simp at h
  | left b _ ih => exact Via.left b (ih h)
  | @right j z b w ih =>
    rcases mem_insert.mp h with rfl|u
    · exact (Walk.right b w).via
    have := (w.lt u).trans_le (a.gate _ b).right
    exact Via.right b this (ih u)

def Cross (a : Trace B) (e t : ℕ) := src a e ≤ t ∧ t < dst a e

def Clear (a : Trace B) (z : Mask) (t : ℕ) := ∀ e ∈ z, ¬ Cross a e t

lemma Walk.pass (w : Walk a k z) (gap : a.t i ≤ j) (after : j < a.t (i+1))
    (h : i ≤ k) (c : Clear a z j) : Via a k i z := by
  induction w with
  | start => rw [Nat.eq_zero_of_le_zero h];exact Walk.start.via
  | @left m z b w ih =>
    rcases h.eq_or_lt with rfl|lt
    · exact (Walk.left b w).via
    refine Via.left b (ih ?_ c)
    have g := a.gate _ b
    by_contra! e
    have l := a.mono e (h.trans b)
    have r := a.mono (show i+1 ≤ m+1 by omega) b
    rw [g.same] at l;omega
  | @right m z b w ih =>
    rcases h.eq_or_lt with rfl|lt
    · exact (Walk.right b w).via
    refine Via.right b (by omega) (ih ?_ (fun _ hx => c _ (mem_insert_of_mem hx)))
    by_contra! e
    have l := a.mono (show a.v m+1 ≤ i from e) (h.trans b)
    have g := (a.gate _ b).hi
    apply c m (mem_insert_self _ _)
    exact ⟨by unfold src;omega,after.trans_le (a.mono (by omega) b)⟩

lemma rank_cut (h : j < a.t B) : ∃ i < B, a.t i ≤ j ∧ j < a.t (i+1) := by
  have ex : ∃ k, j < a.t k := ⟨B,h⟩
  have e := Nat.find_spec ex
  have l := Nat.find_min' ex h
  cases eq : Nat.find ex with
  | zero => rw [eq,a.zero] at e;omega
  | succ k =>
    rw [eq] at e l
    exact ⟨k,l,le_of_not_gt (Nat.find_min ex (show k < Nat.find ex by omega)),e⟩

end ChainLengths.Gains
