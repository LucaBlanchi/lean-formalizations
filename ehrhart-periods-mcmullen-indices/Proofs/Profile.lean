module

public import Proofs.Geometry
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace EhrhartCaps

/-- All indices below the dimension are prescribed. The top coefficient is constant. -/
def Profile {d : ℕ} (p : ℕ → ℕ) (P : Set (Fin d → ℝ)) : Prop :=
  ∃ c : ℕ → ℕ → ℚ,
    (∀ n, L P n = ∑ i ∈ Finset.range (d+1), c i n * (n:ℚ)^i) ∧
    (∀ n, c d n = c d 0) ∧
    ∀ i < d, ∀ k, (∀ n, c i (n+k) = c i n) ↔ p i ∣ k

def Formula {d : ℕ} (p : ℕ → ℕ) (P : Set (Fin d → ℝ)) (m : ℕ) : Prop :=
  ∃ Q : Polynomial ℚ, Q.natDegree ≤ d ∧ ∀ n : ℕ,
    L P n = Q.eval (n:ℚ) - m * ∑ i ∈ Finset.range d, (n:ℚ)^i * Int.fract ((n:ℚ)/(p i))

end EhrhartCaps
