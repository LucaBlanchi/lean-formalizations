module

public import Proofs.Geo.EZ

/-! Crossing degree multiples and bounding the cost of the product. -/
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

lemma cross_left (e : m+n=d) (u : Chains ℤ X (m+1))
    {y : Chains ℤ Y n} (g : RelativeCycle ⊥ y) :
    cross d (bd ℤ u) y ∈ relations ℤ ⊥ d := by
  apply (fills _).mpr
  refine ⟨cross (d+1) u y,?_⟩
  rw [←diff_eq,cross_boundary (by omega),(closed _).mp g,map_zero,smul_zero,add_zero]
  rfl

lemma cross_right (e : m+n=d) {x : Chains ℤ X m} (g : RelativeCycle ⊥ x)
    (v : Chains ℤ Y (n+1)) :
    cross d x (bd ℤ v) ∈ relations ℤ ⊥ d := by
  apply (fills _).mpr
  refine ⟨(-1:ℤ)^m • cross (d+1) x v,?_⟩
  rw [map_smul,←diff_eq,cross_boundary (by omega),(closed _).mp g,map_zero,
    LinearMap.zero_apply,zero_add,smul_smul,←mul_pow]
  norm_num
  rfl

lemma cross_multiple (e : m+n=d) {x z : Chains ℤ X m} {y w : Chains ℤ Y n}
    {a b : ℤ} (h : RelativeCycle ⊥ z) (u : Multiple z x a) (v : Multiple w y b) :
    Multiple (cross d z w) (cross d x y) (a*b) := by
  refine ⟨cross_closed e u.1 v.1,?_⟩
  obtain ⟨c,l⟩ := (fills _).mp u.2
  obtain ⟨t,g⟩ := (fills _).mp v.2
  have f := (relations ℤ (⊥ : (pair X Y).Subcomplex) d).add_mem (cross_left e c v.1)
    (Submodule.smul_mem _ a (cross_right e h t))
  rw [l,g,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,map_sub,smul_sub,
    map_smul,smul_smul,sub_add_sub_cancel] at f
  exact f

lemma map_cost {C : ℝ} (f : Chains ℤ X m →ₗ[ℤ] Chains ℤ Z n)
    (h : ∀ i, mass (f (unit i)) ≤ C) (x : Chains ℤ X m) :
    mass (f x) ≤ mass x * C := by
  have e : f = extend (fun i => f (unit i)) := on_cells fun i => (extend_unit (fun j => f (unit j)) i).symm
  exact (congrArg (fun g : Chains ℤ X m →ₗ[ℤ] Chains ℤ Z n => mass (g x)) e).trans_le
    (extend_cost _ h x)

lemma cross_cost (d : ℕ) (x : Chains ℤ X m) (y : Chains ℤ Y n) :
    mass (cross d x y) ≤ mass x * (mass y * mass (rules d m n)) := by
  apply map_cost ((cross d).flip y) _ x
  intro i
  apply map_cost (cross d (unit i)) _ y
  intro j
  rw [cross,apply_unit]
  exact push_cost _ _

end External

end CapVolume
