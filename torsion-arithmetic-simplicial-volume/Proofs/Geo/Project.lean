module

public import Proofs.Geo.ChainDiff

/-! Maps of simplicial sets preserve cycles, boundaries and degree relations. -/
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

def project (f : X ⟶ Y) : Chains ℤ X m →ₗ[ℤ] Chains ℤ Y m :=
  push (fun x => f.app _ x)

lemma projection_cost (f : X ⟶ Y) (x : Chains ℤ X m) :
    mass (project f x) ≤ mass x := push_cost _ _

lemma projection_diff (f : X ⟶ Y) (x : Chains ℤ X m) :
    diff _ _ (project f x) = project f (diff _ _ x) := by
  apply push_diff (fun {_} x => f.app _ x) _ x
  intro i x j
  exact congrArg (fun g : X _⦋i+1⦌ ⟶ Y _⦋i⦌ => g x) (f.naturality (skip i j).op).symm

lemma projection_rel (f : X ⟶ Y) {x : Chains ℤ X m} (h : x ∈ relations ℤ ⊥ m) :
    project f x ∈ relations ℤ ⊥ m := by
  obtain ⟨y,rfl⟩ := (fills _).mp h
  exact (fills _).mpr ⟨project f y,projection_diff _ _⟩

lemma projection_closed (f : X ⟶ Y) {x : Chains ℤ X m} (h : RelativeCycle ⊥ x) :
    RelativeCycle ⊥ (project f x) := by
  rw [closed,projection_diff,(closed _).mp h,map_zero]

variable {z x : Chains ℤ X m} {y : Chains ℤ Y m} {a b : ℤ}

lemma project_multiple (f : X ⟶ Y) (h : Multiple y (project f z) b) (t : Multiple z x a) :
    Multiple y (project f x) (a*b) := by
  refine ⟨projection_closed f t.1,?_⟩
  have g := projection_rel f t.2
  rw [map_sub,map_smul] at g
  have u := Submodule.add_mem _ g (Submodule.smul_mem _ a h.2)
  rw [smul_sub,smul_smul,sub_add_sub_cancel] at u
  exact u

lemma unique_degree (g : Generator z) (h : Multiple z x a) (t : Multiple z x b) : a = b := by
  apply sub_eq_zero.mp
  apply g.2.2
  simpa only [sub_smul,sub_sub_sub_cancel_left] using Submodule.sub_mem _ t.2 h.2

structure Sheets (k : ℕ) (y : Chains ℤ Y m) (z : Chains ℤ X m) where
  projection : X ⟶ Y
  degree : Multiple y (project projection z) (k:ℤ)
  lift : ∀ {d : ℕ}, Y _⦋d⦌ → Fin k → X _⦋d⦌
  projects : ∀ {d : ℕ} (a : Y _⦋d⦌) i, projection.app _ (lift a i) = a
  reindex : ∀ {d : ℕ} (a : Y _⦋d+1⦌) j, ∃ e : Equiv.Perm (Fin k),
    ∀ i, face j (lift a i) = lift (face j a) (e i)

end External

end CapVolume
