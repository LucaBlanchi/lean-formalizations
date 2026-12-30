module
public import Mathlib.GroupTheory.Commutator.Basic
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

open Classical
/-- A single relabelling of both outputs, for all words and all arities. -/
def SamePairs {G H : Type} [Group G] [Group H] [Finite G] [Finite H] (e : G ≃ H) :=
  ∀ (s : ℕ) (u v : FreeGroup (Fin s)) (a d : G),
    avg (fun x : Fin s → G =>
      if FreeGroup.lift x u = a ∧ FreeGroup.lift x v = d then 1 else 0) =
    avg (fun x : Fin s → H =>
      if FreeGroup.lift x u = e a ∧ FreeGroup.lift x v = e d then 1 else 0)

/-- Theorem B with a finite error term. One bijection per pair of groups
works simultaneously for all arities and both outputs. -/
theorem two_word_families (n p : ℕ) (hn : Odd n) (hn7 : 7 ≤ n) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ (I : Type) (_ : Finite I) (G : I → Type) (_ : ∀ i, Group (G i)) (_ : ∀ i, Finite (G i)),
      (p - (n+12)) * p ^ ((n^2-3*n-16)/2) ≤ p * Nat.card I ∧
      (∀ i, Nat.card (G i) = p^(n+3) ∧ commutator (G i) = Subgroup.center (G i) ∧
        Nat.card (Subgroup.center (G i)) = p^3 ∧ ∀ g : G i, g^p = 1) ∧
      (∀ i j, (G i ≃* G j) → i = j) ∧
      (∀ i j, ∃ e : G i ≃ G j, SamePairs e) := by
  sorry

namespace Reconstruct
open scoped commutatorElement
def simpleWords (s : ℕ) : Subgroup (FreeGroup (Fin s)) :=
  Subgroup.closure {z | ∃ i j : Fin s, i < j ∧
    z = ⁅FreeGroup.of i, FreeGroup.of j⁆}
end Reconstruct

/-- Proposition 2, also valid at the prime 2. -/
theorem commutator_recognition {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    {p r s : ℕ} [Fact p.Prime] (clG : commutator G ≤ Subgroup.center G)
    (clH : commutator H ≤ Subgroup.center H)
    (expG : ∀ a : G, a ^ p = 1) (expH : ∀ a : H, a ^ p = 1)
    (boundG : Nat.card (commutator G) ≤ p^r) (boundH : Nat.card (commutator H) ≤ p^r)
    (sizeG : Nat.card (G ⧸ Subgroup.center G) ≤ p^s)
    (sizeH : Nat.card (H ⧸ Subgroup.center H) ≤ p^s) (same : Nat.card G = Nat.card H)
    (test : ∀ w : Words s r, (∀ i, w i ∈ Reconstruct.simpleWords s) → prob G w = prob H w) :
    Nonempty (G ≃* H) := by
  sorry

/-- Corollary 3. The numerical condition on p^(e-3) is redundant. -/
theorem sharp_variables (p e : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (he : e.Prime) (he5 : 5 ≤ e) :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Finite G) (_ : Finite H),
      Nat.card G = p^(2*e+2) ∧ Nat.card H = p^(2*e+2) ∧ IsEmpty (G ≃* H) ∧
      (∀ s < 2*e, ∀ r, ∀ w : Words s r, prob G w = prob H w) ∧
      ∃ w : Words (2*e) 2, (∀ i, w i ∈ Reconstruct.simpleWords (2*e)) ∧ prob G w ≠ prob H w := by
  sorry

end WordTests
