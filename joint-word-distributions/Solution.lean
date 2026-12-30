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

/-- Theorem B with a finite error term. One bijection per pair of groups
works simultaneously for all arities and both outputs. -/
theorem two_word_families (n p : ℕ) (hn : Odd n) (hn7 : 7 ≤ n) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ (I : Type) (_ : Finite I) (G : I → Type) (_ : ∀ i, Group (G i)) (_ : ∀ i, Finite (G i)),
      (p - (n+12)) * p ^ ((n^2-3*n-16)/2) ≤ p * Nat.card I ∧
      (∀ i, Nat.card (G i) = p^(n+3) ∧ commutator (G i) = Subgroup.center (G i) ∧
        Nat.card (Subgroup.center (G i)) = p^3 ∧ ∀ g : G i, g^p = 1) ∧
      (∀ i j, (G i ≃* G j) → i = j) ∧
      (∀ i j, ∃ e : G i ≃ G j, SamePairs e) := by
  exact conclusion n p hn hn7 hp hp5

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
  exact Reconstruct.recognition clG clH expG expH boundG boundH sizeG sizeH same test

/-- Corollary 3. The numerical condition on p^(e-3) is redundant. -/
theorem sharp_variables (p e : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (he : e.Prime) (he5 : 5 ≤ e) :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Finite G) (_ : Finite H),
      Nat.card G = p^(2*e+2) ∧ Nat.card H = p^(2*e+2) ∧ IsEmpty (G ≃* H) ∧
      (∀ s < 2*e, ∀ r, ∀ w : Words s r, prob G w = prob H w) ∧
      ∃ w : Words (2*e) 2, (∀ i, w i ∈ Reconstruct.simpleWords (2*e)) ∧ prob G w ≠ prob H w := by
  exact Wilson.sharp_variables p e hp hp3 he he5

end WordTests
