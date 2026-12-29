module

public import Proofs.OrbitBound

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {K : Type v} [Field K]
  {V : Type w} [AddCommGroup V] [Module R V] {t m n d e q : ℕ}

open scoped ENNReal
open MeasureTheory
namespace Deck
variable {A : X.Subcomplex} {D : Type u} [Ring D]
  {Γ : Type u} [Group Γ] {Ω : Type u} [MeasurableSpace Ω]
  {μ : Measure Ω} {G : Deck A Γ D}


/-- The integral chain is a cycle modulo the subcomplex and changes of lift. -/
def BaseCycle (G : Deck A Γ D) : {m : ℕ} → Chains ℤ X m → Prop := fun {m} b =>
  match m, b with
  | Nat.zero, _ => True
  | n+1, b => b.sum (fun x z => z • boundary ℤ x) ∈ subchains ℤ A n ⊔
      Submodule.span ℤ {z | ∃ g : Γ, ∃ x r, z = Finsupp.single (G.act g x) r - Finsupp.single x r}

end Deck

end
end CapVolume
