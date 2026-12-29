module
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Sets
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace WordTests
open scoped BigOperators

variable {X : Type} [Finite X]

def avg (f : X → ℝ) : ℝ := by
  letI := Fintype.ofFinite X
  exact 𝔼 x, f x

def lift {G H : Type} [Group G] [Group H] (r : ℕ) (π : G →* H) :
    (Fin r → G) →* (Fin r → H) where
  toFun x i := π (x i)
  map_one' := funext (fun _ => map_one π)
  map_mul' x y := funext (fun i => map_mul π (x i) (y i))

variable {G : Type} [Group G]

def δ (x : G) : ℝ := by classical exact if x = 1 then 1 else 0

abbrev Normal (G : Type) [Group G] := {N : Subgroup G // N.Normal}

instance isNormal (N : Normal G) : N.val.Normal := N.property

abbrev Factor (N : Normal G) := G ⧸ N.val

def multiplicity (G Q : Type) [Group G] [Group Q] :=
  Nat.card {N : Normal G // Nonempty (Factor N ≃* Q)}

structure Irrep (G : Type) [Group G] where
  V : Type
  [add : AddCommGroup V]
  [mod : Module ℂ V]
  [fd : FiniteDimensional ℂ V]
  ρ : Representation ℂ G V
  irred : ρ.IsIrreducible

attribute [instance] Irrep.add Irrep.mod Irrep.fd Irrep.irred

def FaithfulTuple (r : ℕ) (Q : Type) [Group Q] :=
  ∃ p : Fin r → Irrep Q, ∀ g, (∀ i, (p i).ρ g = 1) → g = 1

def AtMost (r : ℕ) (Q : Type) [Group Q] :=
  ∃ k ≤ r, FaithfulTuple k Q

abbrev Words (s r : ℕ) := Fin r → FreeGroup (Fin s)

variable {s r : ℕ}

def prob (G : Type) [Group G] [Finite G] (w : Words s r) :=
  avg (fun x : Fin s → G => δ (lift r (FreeGroup.lift x) w))

section
variable {G H : Type} [Group G] [Group H] [Finite G] [Finite H] {r : ℕ}

/-- Theorem A. Every tuple of words is indexed by its actual entries. -/
theorem classification (hr : 0 < r) :
    (∀ s, ∀ w : Words s r, prob G w = prob H w) ↔
    (∀ (Q : Type) [Group Q] [Finite Q], AtMost r Q → multiplicity G Q = multiplicity H Q) := by
  sorry

/-- Theorem A, finite variable bound at common order N. -/
theorem finite_classification (same : Nat.card G = Nat.card H) :
    (∀ s ≤ (Nat.card G).divisors.card - 1, ∀ w : Words s r, prob G w = prob H w) ↔
    (∀ (Q : Type) [Group Q] [Finite Q], AtMost r Q → multiplicity G Q = multiplicity H Q) := by
  sorry

/-- Recovery of a group admitting a faithful sum of at most r irreducibles. -/
theorem recognition (same : Nat.card G = Nat.card H) (hG : AtMost r G)
    (test : ∀ s ≤ (Nat.card G).divisors.card - 1, ∀ w : Words s r, prob G w = prob H w) :
    Nonempty (G ≃* H) := by
  sorry

end

/-- Strict hierarchy. Binary groups of fixed order suffice and the
separating test uses only r+2 variables. -/
theorem hierarchy (r : ℕ) (hr : 0 < r) :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Finite G) (_ : Finite H),
      Nat.card G = 2^(4*r+5) ∧ Nat.card H = 2^(4*r+5) ∧
      (∀ s, ∀ w : Words s r, prob G w = prob H w) ∧
      ∃ w : Words (r+2) (r+1), prob G w < prob H w := by
  sorry

end WordTests
