module

public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Data.Nat.Digits.Defs
public import Proofs.Definitions

/-! The admissibility conditions on the length function of a family of chains. -/
@[expose] public section
namespace AdditionDefects

/-- An admissible family's lengths are realized by ordinary chains and satisfy
the doubling bound and the binary bound. The sum of the base-two digits is
the number of ones. -/
def Admissible (L : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → Reaches false n (L n) ∧ L (2*n) ≤ L n + 1 ∧
    L n ≤ Nat.log 2 n + (Nat.digits 2 n).sum - 1

/-- Defects up to k. The flag selects either all defects or just stable ones. -/
def segment (L : ℕ → ℕ) (stable : Bool) (k : ℕ) : Set ℝ :=
  {x | x ∈ Set.Icc (0:ℝ) k ∧ ∃ n : ℕ, 0 < n ∧
    (stable = true → ∀ j : ℕ, L (2^j * n) = L n + j) ∧ x = (L n:ℝ) - Real.logb 2 n}

end AdditionDefects
