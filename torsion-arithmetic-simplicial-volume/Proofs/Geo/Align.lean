module

public import Proofs.Geo.ProductCost

/-! The unique aligned projection detected by the two endpoint faces. -/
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

def Aligned (w : (grid m n) _⦋d⦌) :=
  front m (X:=standard m) w.1 = apex m ∧ back n (X:=standard n) w.2 = apex n

lemma missed (i : ℕ) (u : i < m+2) (a : ⦋d⦌ ⟶ ⦋m⦌) (v : ⦋m+1⦌ ⟶ ⦋d⦌) :
    v ≫ a ≫ skip m i ≠ 𝟙 ⦋m+1⦌ := by
  intro e
  let k : Fin (m+2) := ⟨i,u⟩
  have t := congrArg (fun f : ⦋m+1⦌ ⟶ ⦋m+1⦌ => (f k).val) e
  change (if (a (v k)).val < i then (a (v k)).val else (a (v k)).val + 1) = i at t
  split_ifs at t <;> omega

lemma after_start (a : ⦋d⦌ ⟶ ⦋n⦌) (e : n ≤ d) :
    back n (X:=standard n) (start a) = back n (X:=standard n) a := by
  change segment n (d+1) (d+1-n) ≫ start a = segment n d (d-n) ≫ a
  ext j
  have h : segment n (d+1) (d+1-n) j = (segment n d (d-n) j).succ := by
    apply Fin.ext
    change min (d+1-n+j.val) (d+1) = min (d-n+j.val) d + 1
    omega
  change (start a (segment n (d+1) (d+1-n) j)).val = _
  rw [h];rfl

lemma first_skip (a : ⦋d⦌ ⟶ ⦋m⦌) (e : m ≤ d) (i : ℕ) (l : i < m+2) :
    front (m+1) (X:=standard (m+1)) (start (a ≫ skip m i)) = apex (m+1) ↔
      i = 0 ∧ front m (X:=standard m) a = apex m := by
  change segment (m+1) (d+1) 0 ≫ start (a ≫ skip m i) = 𝟙 ⦋m+1⦌ ↔
    i = 0 ∧ segment m d 0 ≫ a = 𝟙 ⦋m⦌
  have h (j : Fin (m+1)) :
      segment (m+1) (d+1) 0 j.succ = (segment m d 0 j).succ := by
    apply Fin.ext
    change min (0+(j.val+1)) (d+1) = min (0+j.val) d+1
    omega
  constructor
  · intro r
    have q (j : Fin (m+1)) : (skip m i (a (segment m d 0 j))).val = j.val+1 := by
      have u := congrArg (fun f : ⦋m+1⦌ ⟶ ⦋m+1⦌ => (f j.succ).val) r
      change (start _ (segment _ _ _ j.succ)).val = j.val+1 at u
      rw [h] at u;exact u
    have g : i = 0 := by
      by_contra v
      let k : Fin (m+1) := ⟨i-1,by omega⟩
      have w := q k
      let z := (a (segment m d 0 k)).val
      change (if z < i then z else z+1) = i-1+1 at w
      split_ifs at w <;> omega
    subst i
    refine ⟨rfl,?_⟩
    ext j
    exact Nat.succ.inj (q j)
  rintro ⟨rfl,r⟩
  ext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    change (start _ (segment _ _ _ j.succ)).val = j.val+1
    rw [h]
    exact congrArg (fun f : ⦋m⦌ ⟶ ⦋m⦌ => (f j).val+1) r

end External

end CapVolume
