module

public import Proofs.Space

@[expose] public section
noncomputable section
namespace WeakQueries

/-- Only functions admitting a finite protocol in P contribute to its
separation. An infinite denominator cannot improve the supremum. -/
def comparison {n : ℕ} (P : Model (Fin n)) :=
  sSup {z | ∃ f : Cube (Fin n) → Bit, nonconstant f ∧ (∃ q b, feasible P f q b) ∧
    z = cost (oneBatch (Fin n)) f / cost P f}

end WeakQueries
