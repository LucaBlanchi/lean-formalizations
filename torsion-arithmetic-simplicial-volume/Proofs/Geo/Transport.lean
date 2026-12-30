module

public import Proofs.Geo.Copies
public import Proofs.Geo.FromRank

/-! Transporting normalized pairings under simplicial isomorphisms. -/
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

lemma act_natural (f : X ⟶ Y) (x : X _⦋m⦌) (a : ⦋d⦌ ⟶ ⦋m⦌) :
    f.app _ (act x a) = act (f.app _ x) a :=
  congrArg (fun g : X _⦋m⦌ ⟶ Y _⦋d⦌ => g x) (f.naturality a.op)

lemma pull_closed (f : Y ⟶ X) {a : X _⦋m⦌ → R} (c : Closed R a) :
    Closed R (fun x : Y _⦋m⦌ => a (f.app _ x)) := by
  intro x
  apply Eq.trans _ (c (f.app _ x))
  exact sum_congr rfl fun i _ => congrArg (fun b => (-1:R)^i • a b) (act_natural f x (skip m i))

lemma pull_normal (f : Y ⟶ X) {a : X _⦋m⦌ → R} (c : Normal a) :
    Normal (fun x : Y _⦋m⦌ => a (f.app _ x)) := by
  intro n x t h
  apply c _ (f.app _ x) t
  rwa [←act_natural]

omit [Fact p.Prime] in
lemma project_modular (f : X ⟶ Y) {x : Chains ℤ X m} (u : Modular p x) :
    Modular p (project f x) := by
  obtain ⟨a,t⟩ := u
  exact ⟨project f a,by rw [projection_diff,t,map_smul]⟩

lemma read_iso (e : X ≅ Y) (a : X _⦋m⦌ → R) (x : Chains ℤ X m) :
    read (fun t : Y _⦋m⦌ => a (e.inv.app _ t)) (project e.hom x) = read a x := by
  have t : (read (fun t : Y _⦋m⦌ => a (e.inv.app _ t))).comp (project e.hom) = read a := by
    refine on_cells fun i => ?_
    rw [LinearMap.comp_apply,project,push_unit,read_unit,read_unit]
    exact congrArg a (congrArg (fun f : X ⟶ X => f.app _ i) e.hom_inv_id)
  exact LinearMap.congr_fun t x

omit [Fact p.Prime] in
lemma Paired.transport (e : X ≅ Y) (h : Paired p X m k) : Paired p Y m k := by
  obtain ⟨a,x,c,v⟩ := h
  exact ⟨fun i t => a i (e.inv.app _ t),fun i => project e.hom (x i),
    fun i => ⟨pull_closed e.inv (c i).1,pull_normal e.inv (c i).2.1,project_modular e.hom (c i).2.2⟩,
    fun i j => (read_iso e _ _).trans (v i j)⟩

end External

end CapVolume
