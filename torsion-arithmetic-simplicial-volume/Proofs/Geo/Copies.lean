module

public import Proofs.Geo.Transfer
public import Proofs.Geo.Common

/-! Degree bounds and cofinal transfer from maps and face-compatible lifts. -/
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

def FixedSource {ι : Type*} {V : ι → SSet.{u}} (z : ∀ i, Chains ℤ (V i) m) (a : ℤ) :=
  ∃ (U : SSet.{u}) (c : Chains ℤ U m), RelativeCycle ⊥ c ∧
    ∀ i, ∃ f : U ⟶ V i, Multiple (z i) (project f c) a

def SheetsOf {ι : Type*} {V : ι → SSet.{u}} (z : ∀ i, Chains ℤ (V i) m) (d : ι → ℕ) :=
  ∃ (U : SSet.{u}) (c : Chains ℤ U m), Generator c ∧
    ∀ i, Nonempty (Sheets (d i) c (z i))

def Refinement {ι : Type*} (F : Family.{u} ι m) (P : (I → ℕ) → ι) :=
  ∀ i, ∃ d k, F.degree (P d) = k * F.degree i ∧
    Nonempty (Sheets k (F.cycle i) (F.cycle (P d)))

variable {ι : Type*} {V : ι → SSet.{u}} {z : ∀ i, Chains ℤ (V i) m}
  {F : Family.{u} ι m} {P : (I → ℕ) → ι}

lemma fixed_cost {a : ℤ} (h : FixedSource z a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∃ y, Multiple (z i) y a ∧ mass y ≤ C := by
  obtain ⟨U,c,_,t⟩ := h
  refine ⟨mass c,nonneg _,fun i => ?_⟩
  obtain ⟨f,e⟩ := t i
  exact ⟨_,e,projection_cost _ _⟩

lemma cover_cost {d : ι → ℕ} (h : SheetsOf z d) (g : ∀ i, Generator (z i)) (t : ∀ i, 0 < d i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∃ y, Multiple (z i) y 1 ∧ mass y ≤ C * d i := by
  obtain ⟨U,c,l,w⟩ := h
  refine ⟨mass c,nonneg _,fun i => ?_⟩
  obtain ⟨s⟩ := w i
  have v := s.fundamental (x:=c) (g i) l (t i) ⟨l.1,by simp [cast_self]⟩
  exact ⟨_,⟨v.1,by simpa only [one_smul,cast_self] using v.2⟩,(s.cost c).trans_eq (mul_comm _ _)⟩

omit [Fintype I] in
lemma transfer_bound (h : Refinement F P) : Transfer F P := by
  intro i
  obtain ⟨d,k,e,⟨s⟩⟩ := h i
  have t := F.positive (P d)
  rw [e] at t
  exact ⟨d,k,e,fun x v => ⟨_,s.fundamental (F.generator _) (F.generator _)
    (Nat.pos_of_mul_pos_right t) v,s.cost _⟩⟩

lemma vertex_exists {x : Chains ℤ X m} (g : Generator x) : Nonempty (X _⦋0⦌) := by
  have h : x ≠ 0 := fun t => one_ne_zero (g.2.2 1 (by simp [t]))
  obtain ⟨i,_⟩ := Finsupp.support_nonempty_iff.mpr h
  exact ⟨front 0 i⟩

end External

end CapVolume
