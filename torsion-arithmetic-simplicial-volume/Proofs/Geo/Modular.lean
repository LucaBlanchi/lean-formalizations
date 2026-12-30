module

public import Proofs.Geo.Evaluate

/-! Modular cycles, dual families and their exterior products. -/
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

def Modular (p : ℕ) (x : Chains ℤ X m) :=
  ∃ u, diff _ _ x = (p:ℤ) • u

lemma modular_iff {x : Chains ℤ X m} :
    Modular p x ↔ RelativeCycle ⊥ (castTo (ZMod p) x) := by
  cases m with
  | zero => exact iff_of_true ⟨0,by rw [diff_zero,smul_zero]⟩ trivial
  | succ m =>
    rw [Modular,absolute,castTo,bd,←change_linear]
    constructor
    · rintro ⟨u,h⟩
      change change _ (diff X (m+1) x) = _
      rw [h,change_smul]
      simp
    intro e
    obtain ⟨u,h⟩ := divide _ e
    exact ⟨u,h.symm⟩

omit [Fact p.Prime] in
lemma modular_cross {x : Chains ℤ X m} {y : Chains ℤ Y n}
    (e : m+n=d) (h : Modular p x) (t : Modular p y) :
    Modular p (cross d x y) := by
  cases d with
  | zero => exact ⟨0,by rw [diff_zero,smul_zero]⟩
  | succ d =>
    obtain ⟨a,u⟩ := h
    obtain ⟨b,v⟩ := t
    refine ⟨cross d a y + (-1:ℤ)^m • cross d x b,?_⟩
    rw [cross_boundary e,u,v,map_smul,LinearMap.smul_apply,map_smul,smul_add,smul_comm (p:ℤ) ((-1:ℤ)^m)]

def Paired (p : ℕ) (X : SSet.{u}) (d n : ℕ) :=
  ∃ (f : Fin n → X _⦋d⦌ → ZMod p) (x : Fin n → Chains ℤ X d),
    (∀ i, Closed (ZMod p) (f i) ∧ Normal (f i) ∧ Modular p (x i)) ∧
    ∀ i j, read (f i) (x j) = if i=j then 1 else 0

omit [Fact p.Prime] in
lemma Paired.product (a : Paired p X m k) (b : Paired p Y n q) :
    Paired p (pair X Y) (m+n) (k*q) := by
  obtain ⟨f,x,l,r⟩ := a
  obtain ⟨g,y,u,v⟩ := b
  let t := finProdFinEquiv (m:=k) (n:=q)
  let s := t.symm
  refine ⟨fun i => exterior (m+n) (f (s i).1) (g (s i).2),
    fun i => cross (m+n) (x (s i).1) (y (s i).2),fun i =>
      ⟨exterior_closed rfl (l _).1 (u _).1,exterior_normal rfl (l _).2.1 (u _).2.1,
        modular_cross rfl (l _).2.2 (u _).2.2⟩,fun i j => ?_⟩
  rw [eval_cross rfl (l _).2.1 (u _).2.1,r,v]
  by_cases h : i = j
  · subst j; simp
  by_cases e : (s i).1 = (s j).1
  · have w : (s i).2 ≠ (s j).2 := fun q => h (s.injective (Prod.ext e q))
    simp [h,w]
  simp [e,h]

end External

end CapVolume
