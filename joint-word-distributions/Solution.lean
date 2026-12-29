module
public import Proofs

@[expose] public section
noncomputable section
namespace WordTests
open scoped BigOperators

section
variable {G H : Type} [Group G] [Group H] [Finite G] [Finite H] {r : ℕ}

/-- Theorem A. Every tuple of words is indexed by its actual entries. -/
theorem classification (hr : 0 < r) :
    (∀ s, ∀ w : Words s r, prob G w = prob H w) ↔
    (∀ (Q : Type) [Group Q] [Finite Q], AtMost r Q → multiplicity G Q = multiplicity H Q) := by
  exact all_words hr

/-- Theorem A, finite variable bound at common order N. -/
theorem finite_classification (same : Nat.card G = Nat.card H) :
    (∀ s ≤ (Nat.card G).divisors.card - 1, ∀ w : Words s r, prob G w = prob H w) ↔
    (∀ (Q : Type) [Group Q] [Finite Q], AtMost r Q → multiplicity G Q = multiplicity H Q) := by
  exact bounded_words same

/-- Recovery of a group admitting a faithful sum of at most r irreducibles. -/
theorem recognition (same : Nat.card G = Nat.card H) (hG : AtMost r G)
    (test : ∀ s ≤ (Nat.card G).divisors.card - 1, ∀ w : Words s r, prob G w = prob H w) :
    Nonempty (G ≃* H) := by
  exact recognize same hG test

end

/-- Strict hierarchy. Binary groups of fixed order suffice and the
separating test uses only r+2 variables. -/
theorem hierarchy (r : ℕ) (hr : 0 < r) :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Finite G) (_ : Finite H),
      Nat.card G = 2^(4*r+5) ∧ Nat.card H = 2^(4*r+5) ∧
      (∀ s, ∀ w : Words s r, prob G w = prob H w) ∧
      ∃ w : Words (r+2) (r+1), prob G w < prob H w := by
  exact WordTests.separation r hr

end WordTests
