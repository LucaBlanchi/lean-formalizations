module

public import Proofs.Geo.Modular
public import Proofs.Geo.FrontBound

/-! Independent cohomology classes from the modular evaluation pairing. -/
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

def evaluating (R : Type v) [CommRing R] (x : Chains ℤ X m) :
    (X _⦋m⦌ → R) →ₗ[R] R :=
  Finsupp.linearCombination ℤ (fun i => LinearMap.proj i) x

lemma evaluating_eq (x : Chains ℤ X m) (f : X _⦋m⦌ → R) :
    evaluating R x f = read f x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [evaluating]
  | add x y h t => unfold evaluating at *;rw [map_add,LinearMap.add_apply,h,t,map_add]
  | single i a => simp [evaluating,read]

lemma read_diff (x : Chains ℤ X (m+1)) (f : X _⦋m⦌ → R) :
    read (δ R f) x = read f (diff _ _ x) := by
  have t : read (δ R f) = (read f).comp (diff X (m+1)) := by
    refine on_cells (fun i => ?_)
    rw [LinearMap.comp_apply,read_unit,diff_unit,map_sum]
    refine sum_congr rfl (fun j _ => ?_)
    simp [read,zsmul_eq_mul]
  exact LinearMap.congr_fun t x

lemma modular_kills {x : Chains ℤ X m} (g : Modular p x)
    {f : X _⦋m⦌ → ZMod p} (h : f ∈ exacts (ZMod p) X m) : read f x = 0 := by
  cases m with
  | zero =>
    rw [show f = 0 from h,←evaluating_eq,map_zero]
  | succ m =>
    obtain ⟨a,rfl⟩ : ∃ a : X _⦋m⦌ → ZMod p, δ (ZMod p) a = f := h
    obtain ⟨u,t⟩ := g
    rw [read_diff,t,map_smul,zsmul_eq_mul]
    simp

lemma Paired.rank (u : Paired p X d k) {z : Chains (ZMod p) X m}
    (c : RelativeCycle ⊥ z) (v : Detects ⊥ z) (l : d ≤ m) :
    k ≤ Module.finrank (ZMod p) (Cohomology (ZMod p) X d) := by
  obtain ⟨f,x,h,g⟩ := u
  let a (i : Fin k) : cocycles (ZMod p) X d := ⟨f i,(h i).1⟩
  let j := (cap ⊥ z d).rangeRestrict
  have t : FiniteDimensional (ZMod p) (cap ⊥ z d).range := by
    apply Submodule.finiteDimensional_of_le (S₂ := (readBack ⊥ z (m-d)).range)
    exact LinearMap.range_comp_le_range _ _
  rw [Front.cap_dimension _ _ c v d l]
  have r : LinearIndependent (ZMod p) (fun i => j (a i)) := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro y e i
    have q : cap ⊥ z d (∑ k, y k • a k) = 0 := by
      change ∑ k, y k • j (a k) = 0 at e
      rw [←show j (∑ k, y k • a k) = ∑ k, y k • j (a k) by simp only [map_sum,map_smul]] at e
      exact congrArg Subtype.val e
    have b := modular_kills (h i).2.2 (v _ l _ q)
    rw [←evaluating_eq,Submodule.coe_sum,map_sum] at b
    simpa [evaluating_eq,a,g] using b
  simpa using r.fintype_card_le_finrank

end External

end CapVolume
