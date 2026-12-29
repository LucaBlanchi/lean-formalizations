module
public import Proofs

@[expose] public section
noncomputable section
namespace StrongSiblings
open Data Data.G

theorem quantitative (p n : ℕ) [Fact p.Prime] (hn : 3 ≤ n) :
    ∃ m : ℕ, SiblingFamily p n m ∧
      p^(n-3) ≤ m * Nat.gcd n (p * (p^2-1)) ∧ m ≤ p^(n-3) := by
  exact sharp p n hn

theorem arbitrary_families (p N : ℕ) [Fact p.Prime] :
    ∃ n m : ℕ, N ≤ m ∧ SiblingFamily p n m := by
  exact unbounded p N

end StrongSiblings
