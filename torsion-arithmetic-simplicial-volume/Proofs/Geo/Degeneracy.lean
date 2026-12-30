module

public import Proofs.Geo.DualRank

/-! Collapsing a repeated adjacent pair of vertices in ordinal maps. -/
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

def vertex (m i : ℕ) : Fin (m+1) := ⟨min i m,by omega⟩

def Repeats (a : ⦋m⦌ ⟶ ⦋n⦌) (j : ℕ) :=
  a (vertex m j) = a (vertex m (j+1))

def dup (m k : ℕ) : ⦋m+1⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.mkHom {
    toFun := fun j => vertex m (if j.val ≤ k then j.val else j.val - 1)
    monotone' := by
      intro i j h
      change i.val ≤ j.val at h
      change min (if i.val ≤ k then i.val else i.val-1) m ≤
        min (if j.val ≤ k then j.val else j.val-1) m
      split_ifs <;> omega
  }

lemma erase_first (_l : k ≤ m) : skip m k ≫ dup m k = 𝟙 ⦋m⦌ := by
  ext i
  have t : i.val ≤ m := Nat.le_of_lt_succ i.isLt
  let j := if i.val < k then i.val else i.val+1
  change min (if j ≤ k then j else j-1) m = i.val
  unfold j
  split_ifs <;> omega

lemma erase_second (_l : k ≤ m) : skip m (k+1) ≫ dup m k = 𝟙 ⦋m⦌ := by
  ext i
  have t : i.val ≤ m := Nat.le_of_lt_succ i.isLt
  let j := if i.val < k+1 then i.val else i.val+1
  change min (if j ≤ k then j else j-1) m = i.val
  unfold j
  split_ifs <;> omega

lemma after_dup (l : k ≤ m) {i : ℕ} (u : k < i) (v : i < m+2) :
    skip (m+1) (i+1) ≫ dup (m+1) k = dup m k ≫ skip m i := by
  ext j
  have t : j.val ≤ m+1 := Nat.le_of_lt_succ j.isLt
  let a := if j.val < i+1 then j.val else j.val+1
  let b := min (if j.val ≤ k then j.val else j.val-1) m
  change min (if a ≤ k then a else a-1) (m+1) = if b < i then b else b+1
  unfold a b
  split_ifs <;> omega

lemma again {a : ⦋m+1⦌ ⟶ ⦋n⦌} (l : k ≤ m) (t : Repeats a k) :
    dup m k ≫ skip m k ≫ a = a := by
  ext i
  have u : i.val ≤ m+1 := Nat.le_of_lt_succ i.isLt
  by_cases e : i.val = k
  · have g : i = vertex (m+1) k := Fin.ext (by change i.val = min k (m+1);omega)
    have h : skip m k (dup m k i) = vertex (m+1) (k+1) := by
      apply Fin.ext
      let b := min (if i.val ≤ k then i.val else i.val-1) m
      change (if b < k then b else b+1) = min (k+1) (m+1)
      unfold b
      split_ifs <;> omega
    change (a (skip m k (dup m k i))).val = (a i).val
    rw [h,g];exact congrArg Fin.val t.symm
  have h : skip m k (dup m k i) = i := by
    apply Fin.ext
    let b := min (if i.val ≤ k then i.val else i.val-1) m
    change (if b < k then b else b+1) = i.val
    unfold b
    split_ifs <;> omega
  exact congrArg (fun x => (a x).val) h

end External

end CapVolume
