module

public import Proofs.Geo.ChainDiff

/-! Contraction of each universal product by adjoining its least vertex. -/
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

def start (a : ⦋d⦌ ⟶ ⦋m⦌) : ⦋d+1⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.mkHom {
    toFun := Fin.cases 0 a.toOrderHom
    monotone' := by
      intro i j h
      cases i using Fin.cases with
      | zero => simp
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (not_le_of_gt (Fin.succ_pos _) h).elim
        | succ j =>
          simpa using a.toOrderHom.monotone (Fin.succ_le_succ_iff.mp h)
  }

def initial (m n : ℕ) : (grid m n) _⦋0⦌ := (⦋0⦌.const ⦋m⦌ 0, ⦋0⦌.const ⦋n⦌ 0)

def cone (x : (grid m n) _⦋d⦌) : (grid m n) _⦋d+1⦌ := (start x.1,start x.2)

lemma start_zero (a : ⦋d⦌ ⟶ ⦋m⦌) : skip d 0 ≫ start a = a := by
  ext j
  have t : skip d 0 j = j.succ := by
    apply Fin.ext
    change (if j.val < 0 then j.val else j.val + 1) = j.val + 1
    simp
  change (start a (skip d 0 j)).val = _
  rw [t]
  rfl

lemma start_more (a : ⦋d+1⦌ ⟶ ⦋m⦌) (i : ℕ) :
    skip (d+1) (i+1) ≫ start a = start (skip d i ≫ a) := by
  ext j
  change (start a (skip (d+1) (i+1) j)).val = _
  cases j using Fin.cases with
  | zero =>
    rw [show skip (d+1) (i+1) 0 = 0 by
      apply Fin.ext
      change (if 0 < i+1 then 0 else 0 + 1) = 0
      simp]
    rfl
  | succ j =>
    rw [show skip (d+1) (i+1) j.succ = (skip d i j).succ by
      apply Fin.ext
      change (if j.val+1 < i+1 then j.val+1 else j.val+1+1) =
        (if j.val < i then j.val else j.val+1)+1
      split_ifs <;> omega]
    rfl

lemma cone_zero (x : (grid m n) _⦋d⦌) : face 0 (cone x) = x :=
  Prod.ext (start_zero x.1) (start_zero x.2)

lemma cone_more (x : (grid m n) _⦋d+1⦌) (i : ℕ) :
    face (i+1) (cone x) = cone (face i x) :=
  Prod.ext (start_more x.1 i) (start_more x.2 i)

lemma cone_point (x : (grid m n) _⦋0⦌) : face 1 (cone x) = initial m n := by
  have h {k : ℕ} (a : ⦋0⦌ ⟶ ⦋k⦌) : skip 0 1 ≫ start a = ⦋0⦌.const ⦋k⦌ 0 := by
    ext j
    rw [show j = 0 from @Subsingleton.elim (Fin 1) inferInstance j 0]
    rfl
  exact Prod.ext (h x.1) (h x.2)

end External

end CapVolume
