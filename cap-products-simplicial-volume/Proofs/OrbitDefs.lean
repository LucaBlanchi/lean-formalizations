module

public import Proofs.Measured
public import Proofs.CrossDescend

@[expose] public section

open scoped Simplicial ENNReal
open Finset MeasureTheory
namespace CapVolume

noncomputable section

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {D : Type u} [Ring D]
  {Γ : Type u} [Group Γ] {Ω : Type u} [MeasurableSpace Ω]
  {m n d q : ℕ}

namespace Deck
variable (G : Deck A Γ D)

/-- A measurable probability action and the function-algebra part of the
crossed product. Bounded integer functions are represented by simple
functions and zero a.e. representatives are killed. -/
structure Crossed (μ : Measure Ω) where
  act : Γ → Ω → Ω
  one : ∀ x, act 1 x = x
  mul : ∀ g h x, act (g*h) x = act g (act h x)
  pmp : ∀ g, MeasurePreserving (act g) μ μ
  ι : SimpleFunc Ω ℝ →+* D
  ae : ∀ f : SimpleFunc Ω ℤ, (∀ᵐ x ∂μ, f x = 0) → ι (realCoeff f) = 0
  equiv : ∀ g (f : SimpleFunc Ω ℤ), ι (realCoeff (f.comp (act g) (pmp g).measurable)) =
    (G.ρ g⁻¹).val * ι (realCoeff f) * (G.ρ g).val

variable {μ : Measure Ω}

namespace Crossed
variable {G : Deck A Γ D} (P : G.Crossed μ)

def rel (n : ℕ) : Submodule ℤ (Ch (SimpleFunc Ω ℤ) X n) :=
  (Submodule.span ℤ {c | ∃ x ∈ A.obj _, ∃ r, c = Finsupp.single x r} ⊔
    Submodule.span ℤ {c | ∃ g : Γ, ∃ x, ∃ r : SimpleFunc Ω ℤ,
      c = Finsupp.single (G.act g x) r -
      Finsupp.single x (r.comp (P.act g) (P.pmp g).measurable)}) ⊔
    Submodule.span ℤ {c | ∃ x, ∃ r : SimpleFunc Ω ℤ, (∀ᵐ ω ∂μ, r ω = 0) ∧ c = Finsupp.single x r}

def isCycle : {m : ℕ} → Ch (SimpleFunc Ω ℤ) X m → Prop := fun {m} c => match m, c with
  | Nat.zero, _ => True
  | n+1, c => c.sum edge ∈ P.rel n

def constant : ℤ →+ SimpleFunc Ω ℤ where
  toFun := SimpleFunc.const Ω
  map_zero' := rfl
  map_add' := by intros; rfl

def represents (c : Ch (SimpleFunc Ω ℤ) X m) (b : Chains ℤ X m) : Prop :=
  c - Finsupp.mapRange.addMonoidHom constant b ∈ P.rel m ⊔
    Submodule.span ℤ {z | ∃ x r, z = edge (n := m) x r}

def massInf (b : Chains ℤ X m) (cost : SimpleFunc Ω ℤ → ℝ≥0∞) :=
  sInf {r | ∃ c : Ch (SimpleFunc Ω ℤ) X m, P.isCycle c ∧ P.represents c b ∧
    ∑ x ∈ c.support, cost (c x) = r}

end Crossed

def fromInt (D : Type u) [Ring D] (b : Chains ℤ X m) : Ch D X m :=
  Finsupp.mapRange.addMonoidHom (Int.castRingHom D).toAddMonoidHom b

end Deck

end
end CapVolume
