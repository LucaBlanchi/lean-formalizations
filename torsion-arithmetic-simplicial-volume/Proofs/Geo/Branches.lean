module

public import Proofs.Geo.Align

/-! Behavior of the endpoint projections in the two recursion branches. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace External

open Degree Profile Spectrum Stable CategoryTheory
variable {Y : SSet.{u}} {Z : SSet.{v}}

def left (i : ℕ) (w : (grid m n) _⦋d⦌) : (grid (m+1) n) _⦋d+1⦌ :=
  cone (tile (face i (apex (m+1))) (apex n) w)

def right (j : ℕ) (w : (grid m n) _⦋d⦌) : (grid m (n+1)) _⦋d+1⦌ :=
  cone (tile (apex m) (face j (apex (n+1))) w)

lemma left_iff (e : m+n=d) (i : ℕ) (l : i < m+2) (w : (grid m n) _⦋d⦌) :
    Aligned (left i w) ↔ i = 0 ∧ Aligned w := by
  change (front (m+1) (X:=standard (m+1)) (start (w.1 ≫ skip m i)) = apex _ ∧
    back n (X:=standard n) (start w.2) = apex _) ↔ _
  erw [first_skip w.1 (by omega) _ l,after_start w.2 (by omega),and_assoc];rfl

lemma right_absent (e : m+n+1=d) (i : ℕ) (l : i < n+2)
    (w : (grid (m+1) n) _⦋d⦌) : ¬Aligned (right i w) := by
  intro t
  have g : back (n+1) (X:=standard (n+1)) (start (w.2 ≫ skip n i)) = apex _ := t.2
  rw [after_start _ (by omega)] at g
  exact missed i l w.2 (segment (n+1) d (d-(n+1))) g

lemma point (a : (standard 0) _⦋d⦌) : front 0 a = apex 0 := by
  change segment 0 d 0 ≫ (show ⦋d⦌ ⟶ ⦋0⦌ from a) = 𝟙 ⦋0⦌
  ext j
  exact congrArg Fin.val (@Subsingleton.elim (Fin 1) inferInstance _ _)

lemma right_iff (i : ℕ) (l : i < n+2) (w : (grid 0 n) _⦋n⦌) :
    Aligned (right i w) ↔ i = 0 ∧ Aligned w := by
  have p := first_skip w.2 le_rfl i l
  unfold Aligned
  rw [point,point,eq_self,true_and,true_and]
  unfold back
  rw [Nat.sub_self,Nat.sub_self]
  exact p

end External

end CapVolume
