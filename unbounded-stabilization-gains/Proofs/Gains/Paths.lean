module

public import Proofs.Trace
public import Mathlib.Data.Finset.Powerset

/-! A path is determined by the ranks at which the right operand is used.
The trace has already suppressed immediate doublings. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset

abbrev Mask := Finset ℕ

inductive Walk {B : ℕ} (a : Trace B) : ℕ → Mask → Prop where
  | start : Walk a 0 ∅
  | left {i : ℕ} {z : Mask} (h : i < B) (w : Walk a (a.u i) z) : Walk a (i+1) z
  | right {i : ℕ} {z : Mask} (h : i < B) (w : Walk a (a.v i) z) : Walk a (i+1) (insert i z)

variable {B i j e f k : ℕ} {a : Trace B} {z y : Mask}

lemma Walk.le (w : Walk a i z) : i ≤ B := by
  cases w <;> omega

lemma Walk.lt (w : Walk a i z) (h : e ∈ z) : e < i := by
  induction w with
  | start => simp at h
  | left b _ ih => exact Nat.lt_succ_of_lt ((ih h).trans_le (a.gate _ b).left)
  | right b _ ih =>
    rcases mem_insert.mp h with rfl|u
    · exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt ((ih u).trans_le (a.gate _ b).right)

lemma Walk.sub (w : Walk a i z) : z ⊆ range i :=
  fun _ h => mem_range.mpr (w.lt h)

lemma empty (a : Trace B) (h : i ≤ B) : Walk a i ∅ := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => exact Walk.start
    | succ i =>
      have l := (a.gate _ h).left
      exact Walk.left h (ih _ (by omega) (by omega))

def tail (z : Mask) (i : ℕ) := z.filter fun j => i ≤ j

def head (z : Mask) (i : ℕ) := z.filter fun j => j < i

@[simp] lemma mem_tail : e ∈ tail z i ↔ e ∈ z ∧ i ≤ e := mem_filter

@[simp] lemma mem_head : e ∈ head z i ↔ e ∈ z ∧ e < i := mem_filter

lemma tail_insert (z : Mask) (hi : i ≤ j) :
    tail (insert j z) i = insert j (tail z i) := by
  simp [tail,filter_insert,hi]

lemma Walk.tail (w : Walk a i z) (j : ℕ) : Walk a i (Gains.tail z j) := by
  induction w with
  | start => simpa [Gains.tail] using (Walk.start (a:=a))
  | left h _ ih => exact Walk.left h ih
  | @right i z h g ih =>
    by_cases b : j ≤ i
    · rw [tail_insert _ b]
      exact Walk.right h ih
    have e : Gains.tail (insert i z) j = ∅ := by
      apply eq_empty_of_forall_notMem
      intro k hx
      obtain ⟨hk,lk⟩ := mem_tail.mp hx
      have := (Walk.right h g).lt hk
      omega
    rw [e];exact empty a h

open scoped Classical

def paths (a : Trace B) (i : ℕ) := (range i).powerset.filter (Walk a i)

@[simp] lemma mem_paths : z ∈ paths a i ↔ Walk a i z :=
  mem_filter.trans ⟨And.right,fun w => ⟨mem_powerset.mpr w.sub,w⟩⟩

lemma paths_bound (a : Trace B) (i : ℕ) : (paths a i).card ≤ 2^i := by
  unfold paths
  exact (card_filter_le _ _).trans_eq (by simp)

lemma paths_zero (a : Trace B) : paths a 0 = {∅} := by
  ext z
  rw [mem_paths,mem_singleton]
  constructor
  · intro h;cases h;rfl
  rintro rfl;exact Walk.start

lemma paths_step (h : i < B) (a : Trace B) :
    paths a (i+1) = paths a (a.u i) ∪ (paths a (a.v i)).image (insert i) := by
  ext z
  simp only [mem_paths,mem_union,mem_image]
  constructor
  · intro g
    cases g with
    | left _ w => exact .inl w
    | right _ w => exact .inr ⟨_,w,rfl⟩
  rintro (w|⟨_,w,rfl⟩)
  · exact .left h w
  exact .right h w

lemma Walk.avoid (w : Walk a i z) (l : i ≤ j) : j ∉ z := fun e => (w.lt e).not_ge l

lemma paths_disjoint (h : i < B) (a : Trace B) :
    Disjoint (paths a (a.u i)) ((paths a (a.v i)).image (insert i)) := by
  apply disjoint_left.mpr
  intro z hz h'
  obtain ⟨y,_,rfl⟩ := mem_image.mp h'
  exact (mem_paths.mp hz).avoid (a.gate _ h).left (mem_insert_self _ _)

lemma insert_inj (h : i < B) (a : Trace B) :
    Set.InjOn (insert i) (paths a (a.v i) : Set Mask) := by
  intro x hx y hy e
  have r := (a.gate _ h).right
  simpa [(mem_paths.mp hx).avoid r,(mem_paths.mp hy).avoid r] using
    congrArg (fun z : Mask => z.erase i) e

end ChainLengths.Gains
