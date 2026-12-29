module
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RingTheory.WittVector.Compare
public import Mathlib.RingTheory.WittVector.Identities
public import Mathlib.RingTheory.WittVector.Teichmuller
public import Mathlib.RingTheory.WittVector.Truncated
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace StrongSiblings
namespace Data.G

abbrev Proper (H : Type) [Group H] := {U : Subgroup H // U ≠ ⊤}

def Similar {H J : Type} [Group H] [Group J] (U : Subgroup H) (T : Subgroup J) : Prop :=
  Nonempty (U ≃* T) ∧ (U = ⊥ ↔ T = ⊥) ∧ (U = Subgroup.center H ↔ T = Subgroup.center J) ∧
    (U = frattini H ↔ T = frattini J)

def SC {H : Type} [Group H] (U T : Subgroup H) :=
  ∃ g : H, ∀ x : H, x ∈ U ↔ g*x*g⁻¹ ∈ T

abbrev divisors (G : Type) [Group G] := {N : Subgroup G // N.Normal ∧ N ≠ ⊥}
instance divisorNormal {G : Type} [Group G] (N : divisors G) : N.val.Normal := N.property.1

def ClassTwo (H : Type) [Group H] : Prop :=
  Subgroup.center H ≠ ⊤ ∧ ∀ z : H, z ∈ Subgroup.center H ↔ ∃ x y : H, x*y*x⁻¹*y⁻¹ = z

def SameRows {H J : Type} [Group H] [Group J] (E : H ≃ J) : Prop :=
  ∀ (k V : Type) [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k H V) [ρ.IsIrreducible],
    ∃ σ : Representation k J V, σ.IsIrreducible ∧
      ∀ x, LinearMap.trace k V (ρ x) = LinearMap.trace k V (σ (E x))

def Brauer (H J : Type) [Group H] [Group J] : Prop :=
  ∃ E : H ≃ J, (∀ x y, IsConj x y ↔ IsConj (E x) (E y)) ∧
    (∀ x (n : ℕ), IsConj (E (x^n)) ((E x)^n)) ∧ SameRows E ∧ SameRows E.symm

def Strong (H J : Type) [Group H] [Group J] : Prop :=
  IsEmpty (H ≃* J) ∧ Brauer H J ∧
  (∃ F : Proper H ≃ Proper J, (∀ U, Similar U.val (F U).val) ∧
    ∀ U T, SC U.val T.val ↔ SC (F U).val (F T).val) ∧
  (∃ Q : divisors H ≃ divisors J, ∀ N, Nonempty ((H ⧸ N.val) ≃* (J ⧸ (Q N).val)))

def SiblingFamily (p n m : ℕ) : Prop :=
  ∃ (H : Fin m → Type) (g : ∀ i, Group (H i)),
    letI : ∀ i, Group (H i) := g

    (∀ i, Finite (H i) ∧ Nat.card (H i) = p^(4*n+4) ∧ ClassTwo (H i)) ∧
      ∀ i j, i ≠ j → Strong (H i) (H j)

end Data.G
open Data Data.G

theorem quantitative (p n : ℕ) [Fact p.Prime] (hn : 3 ≤ n) :
    ∃ m : ℕ, SiblingFamily p n m ∧
      p^(n-3) ≤ m * Nat.gcd n (p * (p^2-1)) ∧ m ≤ p^(n-3) := by
  sorry

theorem arbitrary_families (p N : ℕ) [Fact p.Prime] :
    ∃ n m : ℕ, N ≤ m ∧ SiblingFamily p n m := by
  sorry

end StrongSiblings
