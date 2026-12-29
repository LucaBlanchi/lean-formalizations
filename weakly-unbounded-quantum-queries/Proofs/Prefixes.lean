module

public import Proofs.Flat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A split triangular form. Each branch has m pairs of tables. The last
Walsh transform introduces a bilinear cross-term depending on A alone. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset
open scoped Classical

abbrev Blocks (m : ℕ) := Bool × Fin m
abbrev Tables (m : ℕ) := Bool × Blocks m

variable {V A : Type} [AddCommGroup V] {m : ℕ}

def before (a : Fin m → V) (n : ℕ) := ∑ i, if i.val < n then a i else 0

@[simp] theorem before_zero (a : Fin m → V) : before a 0 = 0 := by simp [before]

theorem before_step (a : Fin m → V) (i : Fin m) :
    before a (i.val+1) = a i + before a i.val := by
  calc
    _ = ∑ j : Fin m, ((if j=i then a i else 0) + (if j.val < i.val then a j else 0)) := by
      refine sum_congr rfl fun j _ => ?_
      by_cases h : j=i
      · simp [h]
      have he : j.val < i.val+1 ↔ j.val < i.val := by omega
      simp only [he,ite_eq_right h,zero_add]
    _ = _ := by rw [sum_add_distrib];simp [before]

def side (a : Blocks m → V) (t : Bool) : Fin m → V := fun i => a (t,i)

def prefixes (a : Blocks m → V) : Blocks m → V :=
  fun i => before (side a i.1) (i.2.val+1)

theorem prefixes_injective :
    Function.Injective (prefixes (V:=V) (m:=m)) := by
  intro a b h
  funext i
  obtain ⟨t,j⟩ := i
  have hp (i : Fin m) : before (side a t) (i.val+1) = before (side b t) (i.val+1) :=
    congrFun h (t,i)
  have he : before (side a t) j.val = before (side b t) j.val := by
    by_cases hz : j.val=0
    · simp [hz]
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ j.val)] using hp ⟨j.val-1,by omega⟩
  have hu := hp j
  rw [before_step,before_step,he] at hu
  exact add_right_cancel hu

def lefts (a : Tables m → V) : Blocks m → V := fun i => a (false,i)
def rights (a : Tables m → V) : Blocks m → V := fun i => a (true,i)
def combine (a b : Blocks m → V) : Tables m → V := fun i => if i.1 then b i.2 else a i.2

namespace Form

variable (L : Form V)

def cross (a : Blocks m → V) :=
  L.dot (before (side a false) m) (before (side a true) m)

def score (a : Tables m → V) :=
  L.cross (lefts a) + (L.array (Blocks m)).dot (prefixes (lefts a)) (rights a)

def partialSign (a b : Fin m → V) (n : ℕ) :=
  before (fun i : Fin m => L.dot (before a (i.val+1)) (b i)) n

theorem score_eq (a : Tables m → V) :
    L.score a = L.cross (lefts a) +
      (L.partialSign (side (lefts a) true) (side (rights a) true) m +
       L.partialSign (side (lefts a) false) (side (rights a) false) m) := by
  simp [score,array,Blocks,Fintype.sum_prod_type,prefixes,partialSign,before,side]

theorem partial_step (a b : Fin m → V) (i : Fin m) :
    L.partialSign a b (i.val+1) =
      L.dot (before a (i.val+1)) (b i)+L.partialSign a b i.val :=
  before_step _ _

def restrictInput (e : Tables m × V ↪ A) (a b : Blocks m → V) : Cube A :=
  Function.extend e (fun p => L.dot (combine a b p.1) p.2) (fun _ => 0)

def blockEntry (e : Tables m × V ↪ A) (i : Tables m) (x : V) := e (i,x)

theorem valid_restrict (e : Tables m × V ↪ A) (a b : Blocks m → V) :
    L.labels (blockEntry e) (L.restrictInput e a b) (combine a b) := by
  intro i x
  exact e.injective.extend_apply _ _ (i,x)

def exampleFn (e : Tables m × V ↪ A) := L.target (blockEntry e) L.score

def flatExample (e : Tables m × V ↪ A) :
    Flat (L.array (Blocks m)) (L.exampleFn e) where
  input := L.restrictInput e
  perm := prefixes
  extra := L.cross
  inj := prefixes_injective
  answer a b := (L.valid_restrict e a b).answer L.score
  raw i := by
    by_cases h : ∃ t, e t = i
    · obtain ⟨⟨⟨t,j⟩,x⟩,rfl⟩ := h
      cases t
      · refine ⟨Pi.single j x,0,fun a b => ?_⟩
        rw [L.single,(L.array _).zero,add_zero,L.symm x]
        exact L.valid_restrict e a b _ _
      refine ⟨0,Pi.single j x,fun a b => ?_⟩
      rw [L.single,(L.array _).zero,zero_add,L.symm x]
      exact L.valid_restrict e a b _ _
    exact ⟨0,0,fun a b => by simp [restrictInput,Function.extend,h]⟩

end Form
end WeakQueries
