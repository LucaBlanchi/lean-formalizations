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

def tower (t : ℕ) : ℕ := 2^(2^t)

end AMC
