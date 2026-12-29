module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.DerivedSet

/-! Addition–multiplication chains without subtraction. -/
@[expose] public section
namespace AMC

/-- Only indices through r are used. The input at index zero costs nothing. -/
def Chain (a : ℕ → ℕ) (r : ℕ) : Prop :=
  a 0 = 1 ∧ ∀ i < r, ∃ j ≤ i, ∃ k ≤ i,
    a (i+1) = a j + a k ∨ a (i+1) = a j * a k

def Reaches (n r : ℕ) : Prop := ∃ a : ℕ → ℕ, Chain a r ∧ a r = n

noncomputable def length (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ r, Reaches n r then Nat.find h else 0

noncomputable def defect (n : ℕ) : ℝ :=
  (length n : ℝ) - 1 - Real.logb 2 (Real.logb 2 n)

def Stable (n : ℕ) : Prop := ∀ j : ℕ, length (n^(2^j)) = length n + j

def defects : Set ℝ := {x | ∃ n : ℕ, 1 < n ∧ x = defect n}

/-- Defects of stable integers. Their equality with the minima along squaring orbits
is proved separately. -/
def stableDefects : Set ℝ := {x | ∃ n : ℕ, 1 < n ∧ Stable n ∧ x = defect n}

def padded : Set ℝ := {x | ∃ n : ℕ, 1 < n ∧ ∃ k : ℕ, x = defect n + k}

/-- The doubly exponential scale of Section 1. -/
def tower (t : ℕ) : ℕ := 2^(2^t)

/-- For w = 1 this is P(X). For w = 2 it is the monic reciprocal of F(X)
in Section 5. All positive terms are added before the natural subtraction. -/
def quartic (w x : ℕ) : ℕ := x^4 + 2*x^3 + 2*w*x + w^2 - w*x^2

/-- A straight-line program allowing negative intermediate values. -/
def SignedReaches (n r : ℕ) : Prop :=
  ∃ a : ℕ → ℤ, a 0 = 1 ∧ a r = (n:ℤ) ∧ ∀ i < r, ∃ j ≤ i, ∃ k ≤ i,
    a (i+1) = a j + a k ∨ a (i+1) = a j * a k ∨ a (i+1) = a j - a k

noncomputable def tau (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ r, SignedReaches n r then Nat.find h else 0

noncomputable def stableLength (n : ℕ) : ℕ :=
  sInf (Set.range (fun j : ℕ => length (n^(2^j)) - j))

noncomputable def gain (n : ℕ) : ℕ := length n - stableLength n

end AMC
