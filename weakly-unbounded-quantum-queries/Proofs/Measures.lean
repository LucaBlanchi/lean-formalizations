module

public import Proofs.Definitions

/-! A standard two-outcome projective measurement is specified by its
orthogonal involution, with eigenvalues +1 and -1. -/
@[expose] public section
noncomputable section
namespace WeakQueries

def measured {A : Type}
    (B : ∀ W : Type, [Fintype W] → ℕ → (Cube A → W → ℝ) → Prop) : Model A :=
  fun q p => ∃ (W : Type) (_ : Fintype W) (u : Cube A → W → ℝ) (M : Gate W),
    B W q u ∧ (∀ y, M.act (M.act y) = y) ∧ p = fun x => inner (u x) (M.act (u x))

def standard (A : Type) := Mix (measured (Run A))
def oneBatch (A : Type) := Mix (measured (Batch A))

end WeakQueries
