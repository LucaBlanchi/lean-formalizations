module

public import Proofs.Geo.Normalize

/-! Realizing homology functionals by normalized cocycles over the residue field. -/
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

lemma realize (g : homology (ZMod p) (⊥ : X.Subcomplex) d →ₗ[ZMod p] ZMod p) :
    ∃ f : X _⦋d⦌ → ZMod p, Closed (ZMod p) f ∧ Normal f ∧
      ∀ (x : Chains ℤ X d) (y : homology (ZMod p) (⊥ : X.Subcomplex) d), Modular p x →
        (relations (ZMod p) ⊥ d).mkQ (castTo (ZMod p) x) = y.val → read f x = g y := by
  obtain ⟨l,h⟩ := g.exists_extend
  let a := fun x : X _⦋d⦌ => l (classOf (ZMod p) ⊥ x)
  have hc : Closed (ZMod p) a := by
    intro x
    simpa only [a,map_sum,map_smul,map_zero] using congrArg l (classOf_closed (ZMod p) ⊥ d x)
  obtain ⟨f,u,v,t⟩ := normalized_form _ hc
  refine ⟨f,u,v,fun x y hx hy => ?_⟩
  have b := modular_kills hx t
  rw [←evaluating_eq,map_sub,sub_eq_zero,evaluating_eq,evaluating_eq] at b
  rw [←b,←h,LinearMap.comp_apply,Submodule.subtype_apply,←hy]
  clear hy hx b
  induction x using Finsupp.induction_linear with
  | zero => simp [castTo]
  | add x y i j => unfold castTo at *;rw [map_add,map_add,map_add,map_add,i,j]
  | single i t =>
    rw [show Finsupp.single i t = t • unit i by simp [unit],map_smul,read_unit,
      castTo,change_smul,map_smul,map_smul,zsmul_eq_mul]
    simp [a,unit,classOf]

lemma lift_class (x : homology (ZMod p) (⊥ : X.Subcomplex) d) :
    ∃ y : Chains ℤ X d, Modular p y ∧
      (relations (ZMod p) ⊥ d).mkQ (castTo (ZMod p) y) = x.val := by
  obtain ⟨c,h,t⟩ := Submodule.mem_map.mp x.property
  let y := c.mapRange (fun a => (a.val:ℤ)) (by simp)
  have g : castTo (ZMod p) y = c := by ext;simp [castTo,y]
  exact ⟨y,modular_iff.mpr (by rw [g];exact (mem_cycles _ _).mp h),by rw [g,t]⟩

end External

end CapVolume
