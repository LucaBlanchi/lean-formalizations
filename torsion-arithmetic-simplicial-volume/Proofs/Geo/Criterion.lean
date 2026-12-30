module

public import Proofs.Geo.Flat

/-! The same integral test reads degree one with all the new coefficients. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Degree

open Profile

variable {z : Chains ℤ X m}

def Test.weight (w : Test z) (x : X _⦋m⦌) : ℤ := w.eval (Finsupp.single x 1)

def Test.apply (w : Test z) (R : Type v) [CommRing R] : Chains R X m →ₗ[R] R :=
  Finsupp.linearCombination R (fun x => (w.weight x:R))

lemma Test.integral (w : Test z) (y : Chains ℤ X m) :
    w.apply R (castTo R y) = (w.eval y:R) := by
  induction y using Finsupp.induction_linear with
  | zero => simp [castTo]
  | add y v a b => unfold castTo at *;simp only [map_add,a,b,Int.cast_add]
  | single x a =>
    have e : w.eval (Finsupp.single x a) = a * w.weight x := by
      rw [weight,←smul_eq_mul,←map_smul,Finsupp.smul_single,smul_eq_mul,mul_one]
    simp [apply,castTo,e]

lemma Test.vanishes (w : Test z) (c : Chains R X m) (t : c ∈ relations R ⊥ m) :
    w.apply R c = 0 := by
  rw [relations,empty_sub,sup_eq_right.mpr bot_le] at t
  induction t using Submodule.span_induction with
  | mem c h =>
    obtain ⟨x,rfl⟩ := h
    rw [←change_bd (Int.castRingHom R)]
    erw [w.integral (boundary ℤ x),w.zero _ (Submodule.mem_sup_right
      (Submodule.subset_span ⟨x,rfl⟩)),Int.cast_zero]
  | zero => simp
  | add _ _ _ _ e g => simp [e,g]
  | smul a _ _ e => simp [e]

lemma Test.read (w : Test z) (g : Generates (castTo R z)) (c : Chains R X m)
    (h : RelativeCycle ⊥ c) :
    w.apply R c = 1 ↔ c - castTo R z ∈ relations R ⊥ m := by
  have t := w.integral (R:=R) z
  rw [w.unit,Int.cast_one] at t
  constructor
  · intro j
    obtain ⟨r,d⟩ := g c h
    have e := w.vanishes _ d
    rw [map_sub,map_smul,j,t,smul_eq_mul,mul_one,sub_eq_zero] at e
    simpa only [←e,one_smul] using d
  intro d
  have e := w.vanishes _ d
  rwa [map_sub,t,sub_eq_zero] at e

lemma Test.pack_apply (w : Test z) (s : I → X _⦋m⦌) (x : I → R) :
    w.apply R (pack s x) = ∑ i, x i * (w.weight (s i):R) := by
  simp [pack,apply]

def Represents (z : Chains ℤ X m) (c : Chains R X m) :=
  RelativeCycle ⊥ c ∧ c - castTo R z ∈ relations R ⊥ m

lemma Test.criterion {z : Chains ℤ X (m+1)} (w : Test z) (g : Generates (castTo R z))
    {I : Type} [Fintype I] (s : I → X _⦋m+1⦌) (x : I → R) :
    BoundaryMinors.Fundamental (incidence X m) w.weight s x ↔ Represents z (pack s x) := by
  rw [BoundaryMinors.Fundamental,Represents,←w.pack_apply]
  have e : BoundaryMinors.Cycle (incidence X m) s x ↔ RelativeCycle ⊥ (pack s x) :=
    (packed _ _).symm
  rw [e]
  exact and_congr_right (w.read g _)

end Degree

end CapVolume
