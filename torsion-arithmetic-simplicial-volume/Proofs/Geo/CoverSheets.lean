module

public import Proofs.Geo.Covering
public import Proofs.Geo.Transport

/-! Finite fibers give face-compatible lift systems by uniqueness of lifts. -/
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

open Convexity
variable {U V : TopCat.{u}} {f : U ⟶ V}

abbrev Fiber (f : U ⟶ V) (x : (singular V) _⦋d⦌) :=
  {y : (singular U) _⦋d⦌ // (TopCat.toSSet.map f).app _ y = x}

def evaluateFiber (f : U ⟶ V) (x : (singular V) _⦋d⦌) (t : Domain d) :
    Fiber f x → {u : U // f u = body V d x t} :=
  fun y => ⟨body U d y.val t,congrArg (fun σ => body V d σ t) y.property⟩

lemma fiber_bijective (h : IsCoveringMap f) (x : (singular V) _⦋d⦌) (t : Domain d) :
    Function.Bijective (evaluateFiber f x t) := by
  constructor
  · intro y z e
    have r := lifts h x t _ (evaluateFiber f x t z).property
    exact Subtype.ext (r.unique ⟨congrArg Subtype.val e,y.property⟩ ⟨rfl,z.property⟩)
  intro b
  obtain ⟨y,⟨t,g⟩,_⟩ := lifts h x t _ b.property
  exact ⟨⟨y,g⟩,Subtype.ext t⟩

def labeling (h : IsCoveringMap f) (v : ∀ b : V, Nonempty (Fin k ≃ {u : U // f u = b}))
    (x : (singular V) _⦋d⦌) : Fin k ≃ Fiber f x :=
  (Classical.choice (v _)).trans (Equiv.ofBijective _
    (fiber_bijective h x (StdSimplex.single 0))).symm

def restrictFiber (f : U ⟶ V) (x : (singular V) _⦋d+1⦌) (j : ℕ) :
    Fiber f x → Fiber f (face j x) :=
  fun y => ⟨face j y.val,(act_natural (TopCat.toSSet.map f) y.val (skip d j)).trans
    (congrArg (face j) y.property)⟩

lemma restrict_injective (h : IsCoveringMap f) (x : (singular V) _⦋d+1⦌) (j : ℕ) :
    Function.Injective (restrictFiber f x j) := by
  intro y z e
  let t : Domain d := StdSimplex.single 0
  refine (fiber_bijective h x (StdSimplex.map (skip d j) t)).1 ?_
  exact Subtype.ext (congrArg (fun a : Fiber f (face j x) => body U d a.val t) e)

lemma lift_sheets (h : IsCoveringMap f) (v : ∀ b : V, Nonempty (Fin k ≃ {u : U // f u = b}))
    {y : Chains ℤ (singular V) m} {z : Chains ℤ (singular U) m}
    (a : Multiple y (project (TopCat.toSSet.map f) z) (k:ℤ)) : ∃ s : Sheets k y z, s.projection = TopCat.toSSet.map f := by
  let e := fun {d} (x : (singular V) _⦋d⦌) => labeling h v x
  refine ⟨⟨TopCat.toSSet.map f,a,fun x i => (e x i).val,fun x i => (e x i).property,?_⟩,rfl⟩
  intro d x j
  let g := (e (face j x)).symm ∘ restrictFiber f x j ∘ e x
  have t : Function.Injective g := (e _).symm.injective.comp
    ((restrict_injective h x j).comp (e x).injective)
  refine ⟨Equiv.ofBijective g (⟨t,Finite.surjective_of_injective t⟩),fun i => ?_⟩
  exact congrArg Subtype.val ((e (face j x)).apply_symm_apply (restrictFiber f x j (e x i))).symm

end External

end CapVolume
