module

public import Proofs.Geo.Packets

/-! A periodic resolution mapped into the actual sphere chains. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Allowed N r}

def globe (h : Allowed N r) : (j : ℕ) → Sc A (Sphere N) (2*j)
  | 0 => seed _
  | j+1 => if q : 2*j+1 < N then total h (arc h q (globe h j)) else 0

lemma globe_zero (h : Allowed N r) : globe (A:=A) h 0 = seed _ := rfl
lemma globe_succ (h : Allowed N r) (q : 2*j+1 < N) :
    globe (A:=A) h (j+1) = total h (arc h q (globe h j)) := by
  rw [globe,dite_eq_left q]

lemma seed_inv (h : Allowed N r) (a : ZMod (2*r)) :
    shift h a (seed (A:=A) _) = seed _ := by
  rw [seed,shift,push_cell,eq_empty (post _ _)]

lemma globe_inv (h : Allowed N r) (a : ZMod (2*r)) :
    shift h a (globe (A:=A) h j) = globe h j := by
  cases j with
  | zero => exact seed_inv h a
  | succ j =>
    rw [globe]
    split
    · exact shift_total _ _ _
    exact map_zero _

lemma globe_first (h : Allowed N r) (j : ℕ) :
    Inside (First N j) (globe (A:=A) h j) := by
  induction j with
  | zero => change Inside _ (seed (A:=A) (Sphere N)); exact fun _ _ z => isEmptyElim z
  | succ j ih =>
    rw [globe]
    split
    · exact total_first h _ ih
    exact inside_zero _

lemma globe_stage (h : Allowed N r) (q : 2*j ≤ N) :
    Stage (Live N j) (globe (A:=A) h j) := by
  induction j with
  | zero => rw [live_zero];exact Stage.start
  | succ j ih =>
    rw [globe_succ h (by omega : 2*j+1 < N)]
    exact full_stage h _ (globe_first h j) (ih (by omega)) (globe_inv h)

lemma globe_cheap (h : Allowed N r) (q : 2*j ≤ N) :
    Cheap (globe (A:=A) h j) ((2*r)^j) := by
  induction j with
  | zero => rw [pow_zero];exact Cheap.seed _
  | succ j ih =>
    rw [globe_succ h (by omega : 2*j+1 < N),pow_succ]
    exact (((ih (by omega)).cone _).push _ |>.cone _).total h

end CyclicBar.Geo
