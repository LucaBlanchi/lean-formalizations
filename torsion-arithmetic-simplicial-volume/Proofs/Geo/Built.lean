module

public import Proofs.Geo.Assemble

/-! Product hypotheses from factor maps, ranks and lifts of simplices. -/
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

variable {ι : Type*} {F : Family.{u} ι m} {P : (I → ℕ) → ι} {D : I → ℕ}

def Structured (F : Family.{u} ι m) (P : (I → ℕ) → ι) (D : I → ℕ) :=
  (∃ (V : (I → ℕ) → SSet.{u}) (z : ∀ d, Chains ℤ (V d) (m+1)),
    Assembly D z univ ∧ ∀ d, ∃ e : V d ≅ F.space (P d),
      Degree.Represents (F.cycle (P d)) (project e.hom (z d))) ∧
  ∀ (d : I → ℕ) (p : ℕ), ∀ [Fact p.Prime],
    Detects ⊥ (castTo (ZMod p) (F.cycle (P d)))

lemma build_product (g : Structured F P D) :
    ProductRank F P D ∧ ∃ C : ℝ, 0 ≤ C ∧ ProductCycles F P D C := by
  obtain ⟨⟨V,z,u,h⟩,v⟩ := g
  constructor
  · intro d p _
    obtain ⟨j,l,w⟩ := u.pairings d p Fact.out
    rw [rate_eq] at w
    obtain ⟨e,_⟩ := h d
    have q := v d p
    exact ⟨q,j,l,(w.transport e).rank (change_cycle _ (F.generator _).1) q l⟩
  obtain ⟨C,c,t⟩ := u.combinations
  refine ⟨C,c,fun d p => ?_⟩
  obtain ⟨e,f⟩ := h d
  obtain ⟨y,a,b⟩ := t d p
  have q : Multiple (F.cycle (P d)) (project e.hom (z d)) 1 :=
    ⟨f.1,by simpa only [one_smul,cast_self] using f.2⟩
  have r := project_multiple e.hom q a
  rw [index_eq,mul_one] at r
  rw [rate_eq] at b
  exact ⟨_,r,(projection_cost _ _).trans b⟩

end External

end CapVolume
