module
public import Proofs.Numerals
public import Proofs.Definitions
public import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Binary linear codes and tail probabilities. -/
@[expose] public section
noncomputable section
namespace ParityComposition
namespace Code
open Finset
open scoped Classical symmDiff

variable {A B W : Type} [Fintype W] [Fintype A] [Fintype B] [DecidableEq A] {q r j : ℕ}
variable {D C H : Finset (Finset A)}


def lin (D : Finset (Finset A)) := ∅ ∈ D ∧ ∀ u ∈ D, ∀ v ∈ D, u ∆ v ∈ D
def mask (s : Finset A) (x : Cube A) := ∏ i ∈ s, sign (x i)
def test (D : Finset (Finset A)) (x : Cube A) := decide (∀ s ∈ D, mask s x = 1)
attribute [local instance] ParityComposition.twoAtLeastTwo in
def tail (n q : ℕ) : ℝ := (#{s : Finset (Fin n) | q < #s}:ℝ) / 2^n

end Code
end ParityComposition
