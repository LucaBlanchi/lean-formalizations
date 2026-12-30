module

public import Proofs.Geo.Criterion

/-! Minimal support in the top homology class and in finite families. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Degree

open Profile

def supportVolume (R : Type v) [CommRing R] (z : Chains ℤ X m) :=
  sInf (Set.ofPred fun n : ℕ => ∃ c : Chains R X m, Represents z c ∧ c.support.card = n)

variable {z : Chains ℤ X m}

lemma represent_self (g : RelativeCycle ⊥ z) : Represents z (castTo R z) :=
  ⟨change_cycle _ g,by simp⟩

lemma minimum (g : RelativeCycle ⊥ z) :
    ∃ c : Chains R X m, Represents z c ∧ c.support.card = supportVolume R z := by
  let S := Set.ofPred fun n : ℕ => ∃ c : Chains R X m, Represents z c ∧ c.support.card = n
  exact Nat.sInf_mem (s:=S) ⟨_,_,represent_self (R:=R) g,rfl⟩

lemma support_le {c : Chains R X m} (h : Represents z c) :
    supportVolume R z ≤ c.support.card :=
  Nat.sInf_le (show c.support.card ∈ Set.ofPred (fun n : ℕ =>
    ∃ c : Chains R X m, Represents z c ∧ c.support.card = n) from ⟨c,h,rfl⟩)

lemma enumerate (c : Chains R X m) {n : ℕ} (e : c.support.card = n) :
    ∃ (s : Fin n → X _⦋m⦌) (x : Fin n → R), pack s x = c ∧
      ∀ f : R → ℝ, ∑ i, f (x i) = ∑ j ∈ c.support, f (c j) := by
  let a : Fin n ≃ c.support := Fintype.equivOfCardEq (by simp [e])
  refine ⟨fun i => (a i).val,fun i => c (a i).val,?_,fun f => ?_⟩
  · exact (Equiv.sum_comp a (fun j => Finsupp.single j.val (c j.val))).trans (unpack c)
  rw [Equiv.sum_comp a (fun j => f (c j.val)),univ_eq_attach]
  exact sum_attach c.support (fun j => f (c j))

lemma Test.least {z : Chains ℤ X (m+1)} (w : Test z) (u : RelativeCycle ⊥ z)
    {R : Type} [CommRing R] (g : Generates (castTo R z)) :
    BoundaryMinors.Least (incidence X m) w.weight R (supportVolume R z) := by
  constructor
  · obtain ⟨c,h,t⟩ := minimum (R:=R) u
    obtain ⟨s,x,e,_⟩ := enumerate _ t
    exact ⟨s,x,(w.criterion g s x).mpr (e.symm ▸ h)⟩
  intro I _ s x f
  exact (support_le ((w.criterion g s x).mp f)).trans (pack_count s x)

end Degree

end CapVolume
