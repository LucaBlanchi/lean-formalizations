module

public import Proofs.Scales

/-! Joint computation costs and the additive obstruction. -/
@[expose] public noncomputable section
namespace PolyPowers
open AMC Polynomial Filter Finset

def Emits (a : ℕ → ℕ) (m n r : ℕ) :=
  ∃ b, Chain b r ∧ ∀ j < m, Holds b r (n^a j)

def joint (a : ℕ → ℕ) (m n : ℕ) : ℕ := by
  classical
  exact if h : ∃ r, Emits a m n r then Nat.find h else 0

def Unbounded (a : ℕ → ℕ) (m : ℕ) := ∀ B : ℕ, ∃ n : ℕ, 0 < n ∧
  ∀ j, 0 < j → j < m → joint a j n + B < length (n^a j)

end PolyPowers
