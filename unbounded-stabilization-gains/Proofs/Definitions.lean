module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Ordinary addition chains. The indexing starts at zero. -/
@[expose] public section
namespace ChainLengths

def Chain (a : ℕ → ℕ) (r : ℕ) : Prop :=
  a 0 = 1 ∧ ∀ i < r, ∃ j ≤ i, ∃ k ≤ i, a (i + 1) = a j + a k

def Reaches (n r : ℕ) : Prop := ∃ a : ℕ → ℕ, Chain a r ∧ a r = n

noncomputable def length (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ r, Reaches n r then Nat.find h else 0

noncomputable def stableLength (n : ℕ) : ℕ :=
  sInf (Set.range fun h : ℕ => length (2^h*n) - h)

noncomputable def count (f : ℕ → ℕ) (N s : ℕ) : ℕ :=
  ((Finset.Ico (2^N) (2^(N+1))).filter fun n => f n ≤ N+s).card

/-- For either length, every positive integer of length r is at most 2^r. -/
noncomputable def exactCount (f : ℕ → ℕ) (r : ℕ) : ℕ :=
  ((Finset.Icc 1 (2^r)).filter fun n => f n = r).card

end ChainLengths
