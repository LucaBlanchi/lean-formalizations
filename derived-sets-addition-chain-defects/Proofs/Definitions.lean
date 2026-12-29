module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.DerivedSet

/-! Definitions for ordinary and star addition chains. -/
@[expose] public section
namespace AdditionDefects

/-- Only indices through r are used. The previous term is required in star chains. -/
def Chain (star : Bool) (a : ℕ → ℕ) (r : ℕ) : Prop :=
  a 0 = 1 ∧ ∀ i < r, ∃ j ≤ i, ∃ k ≤ i,
    (star = true → j = i) ∧ a (i + 1) = a j + a k

/-- A chain with exactly r additions. -/
def Reaches (star : Bool) (n r : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, Chain star a r ∧ a r = n

noncomputable def length (star : Bool) (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ r, Reaches star n r then Nat.find h else 0

noncomputable def defect (star : Bool) (n : ℕ) : ℝ :=
  (length star n : ℝ) - Real.logb 2 n

def Stable (star : Bool) (n : ℕ) : Prop :=
  ∀ k : ℕ, length star (2 ^ k * n) = length star n + k

def defects (star : Bool) : Set ℝ :=
  {x | ∃ n : ℕ, 0 < n ∧ x = defect star n}

def stableDefects (star : Bool) : Set ℝ :=
  {x | ∃ n : ℕ, 0 < n ∧ Stable star n ∧ x = defect star n}

/-- Defects with integer slack. This equals the set obtained by allowing nonminimal chains. -/
def padded (star : Bool) : Set ℝ :=
  {x | ∃ n : ℕ, 0 < n ∧ ∃ k : ℕ, x = defect star n + k}

/-- Strictly increasing chains of arbitrary length, the manuscript's auxiliary set E. -/
def increasingDefects (star : Bool) : Set ℝ :=
  {x | ∃ (a : ℕ → ℕ) (r : ℕ), Chain star a r ∧
    (∀ i < r, a i < a (i+1)) ∧ x = (r:ℝ) - Real.logb 2 (a r)}

/-- Defects up to k. The flag selects either all defects or just stable ones. -/
def segment (L : ℕ → ℕ) (stable : Bool) (k : ℕ) : Set ℝ :=
  {x | x ∈ Set.Icc (0:ℝ) k ∧ ∃ n : ℕ, 0 < n ∧
    (stable = true → ∀ j : ℕ, L (2^j * n) = L n + j) ∧ x = (L n:ℝ) - Real.logb 2 n}

end AdditionDefects
