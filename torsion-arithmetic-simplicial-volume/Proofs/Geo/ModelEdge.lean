module

public import Proofs.Geo.Universal

/-! Compatibility of the boundaries of universal product cells. -/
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

lemma induction_cell {P : Chains ℤ X m → Prop} (x : Chains ℤ X m)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b))
    (smul : ∀ (i : X _⦋m⦌) (t : ℤ), P (unit i) → P (t • unit i))
    (base : ∀ i, P (unit i)) : P x := by
  induction x using Finsupp.induction_linear with
  | zero => exact zero
  | add x y a b => exact add x y a b
  | single i a =>
    rw [show Finsupp.single i a = a • unit i by simp [unit]]
    exact smul i a (base i)

lemma natural (J : Rule d) (x : X _⦋m⦌) (y : Y _⦋n⦌)
    (u : Chains ℤ (standard m) e) (v : Chains ℤ (standard n) q) :
    push (tile x y) (applyRule J u v) =
      applyRule J (push (act x) u) (push (act y) v) := by
  induction u using induction_cell with
  | zero => simp
  | add a b g h => simp [g,h]
  | smul i t h => simp only [map_smul,LinearMap.smul_apply,h]
  | base a =>
    induction v using induction_cell with
    | zero => simp
    | add b c g h => rw [map_add,map_add,map_add,map_add,g,h]
    | smul i t h => rw [map_smul,map_smul,map_smul,map_smul,h]
    | base b =>
      rw [apply_unit,push_unit,push_unit,apply_unit,compose]
      have h : (tile x y (d:=d)) ∘ (tile a b) = tile (act x a) (act y b) :=
        funext (tile_twice x y a b)
      rw [h]

def edge (J : Rule d) (u : Chains ℤ X m) (v : Chains ℤ Y n) :=
  applyRule J (diff _ _ u) v + (-1:ℤ)^m • applyRule J u (diff _ _ v)

def modelEdge (J : Rule d) : Rule d :=
  fun m n => edge J (unit (apex m)) (unit (apex n))

lemma model_edge (J : Rule d) (x : X _⦋m⦌) (y : Y _⦋n⦌) :
    push (tile x y) (modelEdge J m n) = edge J (unit x) (unit y) := by
  rw [modelEdge,edge,map_add,map_smul,natural,natural]
  have h {B : SSet.{u}} {m : ℕ} (a : B _⦋m⦌) :
      push (act a) (diff _ _ (unit (apex m))) = diff _ _ (unit a) := by
    rw [←push_diff (fun {_} => act a) (fun {_} => act_face a),push_unit,act_apex]
  rw [h,h,push_unit,push_unit,act_apex,act_apex]
  rfl

end External

end CapVolume
