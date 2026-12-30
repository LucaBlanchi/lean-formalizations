module

public import Proofs.Geo.Costs

/-! Cartesian products and integer chains on simplicial sets. -/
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

def pair (X Y : SSet.{u}) : SSet.{u} where
  obj t := X.obj t × Y.obj t
  map f := ↾fun a => (X.map f a.1,Y.map f a.2)
  map_id := by intros;ext x <;> simp
  map_comp := by intros;ext x <;> simp

def standard (m : ℕ) : SSet.{0} where
  obj t := t.unop ⟶ ⦋m⦌
  map f := ↾fun a => f.unop ≫ a
  map_id := by intros;ext x; simp
  map_comp := by intros;ext x; simp

abbrev grid (m n : ℕ) := pair (standard m) (standard n)

abbrev unit (x : X _⦋m⦌) : Chains ℤ X m := Finsupp.single x 1

abbrev extend (f : X _⦋m⦌ → Chains ℤ Z n) := Finsupp.linearCombination ℤ f

@[simp] lemma extend_unit (f : X _⦋m⦌ → Chains ℤ Z n) (x : X _⦋m⦌) :
    extend f (unit x) = f x := by simp [extend,unit]

lemma on_cells {M : Type*} [AddCommGroup M] {f g : Chains ℤ X m →ₗ[ℤ] M}
    (h : ∀ x, f (unit x) = g (unit x)) : f = g := by
  ext x
  exact h x

lemma extend_cost {C : ℝ} (f : X _⦋m⦌ → Chains ℤ Z n)
    (b : ∀ x, mass (f x) ≤ C) (c : Chains ℤ X m) :
    mass (extend f c) ≤ mass c * C := by
  rw [extend,Finsupp.linearCombination_apply,Finsupp.sum,show mass c = _ from empty_mass c,sum_mul]
  apply (mass_sum _ _).trans
  exact sum_le_sum fun i _ => by rw [mass_smul];exact mul_le_mul_of_nonneg_left (b i) (norm_nonneg _)

@[simp] lemma unit_mass (x : X _⦋m⦌) : mass (unit x) = 1 := by
  simp [mass,empty_mass,unit]

def push (f : X _⦋m⦌ → Z _⦋n⦌) : Chains ℤ X m →ₗ[ℤ] Chains ℤ Z n :=
  extend fun x => unit (f x)

@[simp] lemma push_unit (f : X _⦋m⦌ → Z _⦋n⦌) (x : X _⦋m⦌) :
    push f (unit x) = unit (f x) := extend_unit _ _

lemma push_cost (f : X _⦋m⦌ → Z _⦋n⦌) (c : Chains ℤ X m) :
    mass (push f c) ≤ mass c := by
  simpa [push] using extend_cost (fun x => unit (f x)) (C:=1) (by simp) c

end External

end CapVolume
