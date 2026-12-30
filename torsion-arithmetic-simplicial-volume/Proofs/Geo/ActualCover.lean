module

public import Proofs.Geo.CoverSheets

/-! Transfer of a fundamental class along a finite topological covering. -/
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

variable {U V : TopCat.{u}} {f : U ⟶ V}

lemma topological_sheets (h : IsCoveringMap f) (l : 0 < k)
    (v : ∀ b : V, Nat.card {u : U // f u = b} = k)
    {y : Chains ℤ (singular V) m} {z : Chains ℤ (singular U) m}
    (a : Multiple y (project (TopCat.toSSet.map f) z) (k:ℤ)) : ∃ s : Sheets k y z, s.projection = TopCat.toSSet.map f := by
  refine lift_sheets h ?_ a
  intro b
  exact ⟨(finCongr (v b).symm).trans (Nat.equivFinOfCardPos ((v b).trans_ne l.ne')).symm⟩

lemma cover_transfer (h : IsCoveringMap f) (l : 0 < k)
    (v : ∀ b : V, Nat.card {u : U // f u = b} = k)
    {y : Chains ℤ (singular V) m} {z : Chains ℤ (singular U) m}
    (g : Generator z) (u : Generator y)
    (a : Multiple y (project (TopCat.toSSet.map f) z) (k:ℤ))
    {x : Chains ℤ (singular V) m} (t : Degree.Represents y x) :
    ∃ c, Degree.Represents z c ∧ mass c ≤ (k:ℝ) * mass x ∧
      project (TopCat.toSSet.map f) c = (k:ℤ) • x := by
  obtain ⟨s,e⟩ := topological_sheets h l v a
  exact ⟨_,s.fundamental g u l t,s.cost _,by rw [←e];exact s.projects_sum _⟩

open CategoryTheory.MonoidalCategory

def productIso (U V : TopCat.{u}) :
    pair (singular U) (singular V) ≅ singular (U ⊗ V) :=
  Functor.Monoidal.μIso TopCat.toSSet U V

end External

end CapVolume
