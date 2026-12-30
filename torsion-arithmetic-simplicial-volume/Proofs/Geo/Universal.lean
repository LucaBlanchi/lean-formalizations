module

public import Proofs.Geo.Acyclic

/-! Applying a universal product chain to pairs of simplices. -/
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

open ConcreteCategory

def act (x : X _⦋m⦌) (a : (standard m) _⦋d⦌) : X _⦋d⦌ :=
  X.map (show ⦋d⦌ ⟶ ⦋m⦌ from a).op x

def tile (x : X _⦋m⦌) (y : Y _⦋n⦌) (w : (grid m n) _⦋d⦌) : (pair X Y) _⦋d⦌ :=
  (act x w.1,act y w.2)

def apex (m : ℕ) : (standard m) _⦋m⦌ := 𝟙 ⦋m⦌

@[simp] lemma act_apex (x : X _⦋m⦌) : act x (apex m) = x := by
  change X.map (𝟙 ⦋m⦌).op x = x
  rw [op_id,X.map_id];rfl

lemma act_twice (x : X _⦋m⦌) (a : (standard m) _⦋d⦌) (b : (standard d) _⦋e⦌) :
    act (act x a) b = act x (act a b) := by
  change X.map (show ⦋e⦌ ⟶ ⦋d⦌ from b).op (X.map (show ⦋d⦌ ⟶ ⦋m⦌ from a).op x) =
    X.map ((show ⦋e⦌ ⟶ ⦋d⦌ from b) ≫ (show ⦋d⦌ ⟶ ⦋m⦌ from a)).op x
  rw [←CategoryTheory.comp_apply,←Functor.map_comp,←op_comp]

lemma act_face (x : X _⦋m⦌) (a : (standard m) _⦋d+1⦌) (i : ℕ) :
    face i (act x a) = act x (face i a) := act_twice x a (skip d i)

lemma tile_face (x : X _⦋m⦌) (y : Y _⦋n⦌) (a : (grid m n) _⦋d+1⦌) (i : ℕ) :
    face i (tile x y a) = tile x y (face i a) :=
  Prod.ext (act_face x _ i) (act_face y _ i)

lemma tile_twice (x : X _⦋m⦌) (y : Y _⦋n⦌)
    (a : (standard m) _⦋e⦌) (b : (standard n) _⦋q⦌) (w : (grid e q) _⦋d⦌) :
    tile x y (tile a b w) = tile (act x a) (act y b) w :=
  Prod.ext (act_twice x a w.1).symm (act_twice y b w.2).symm

abbrev Rule (d : ℕ) := ∀ m n, Chains ℤ (grid m n) d

def applyRule (J : Rule d) : Chains ℤ X m →ₗ[ℤ] Chains ℤ Y n →ₗ[ℤ] Chains ℤ (pair X Y) d :=
  Finsupp.linearCombination ℤ fun x => Finsupp.linearCombination ℤ fun y => push (tile x y) (J m n)

@[simp] lemma apply_unit (J : Rule d) (x : X _⦋m⦌) (y : Y _⦋n⦌) :
    applyRule J (unit x) (unit y) = push (tile x y) (J m n) := by
  simp [applyRule,unit]

end External

end CapVolume
