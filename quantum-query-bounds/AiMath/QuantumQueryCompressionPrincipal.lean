module

public import AiMath.QuantumQueryCompression
public import AiMath.QuantumQueryComplexRestriction

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

/-- The circuit compression lemma, now with the substantive restriction
estimate derived from the principal quadratic bound on the actual cutoff
projection. No amplitude-restriction inequality is assumed. -/
theorem BitCircuit.compression_principal {n q : ℕ} {κ : Type*} [Fintype κ]
    {ψ : Cube n → κ → ℂ} (h : BitCircuit n κ q ψ)
    (W : κ → κ → ℂ) (A : Finset (Cube n)) (β e : ℝ)
    (hβ : 0 ≤ β) (hβ1 : β < 1) (hA : A.Nonempty)
    (hprincipal : ∀ v : Cube n → ℝ, (∀ x ∉ A, v x=0) →
      v ⬝ᵥ (cutoffMatrix n q *ᵥ v) ≤ β * (v ⬝ᵥ v))
    (hyes : ∀ x ∈ A, 1-e ≤ acceptance W ψ x)
    (hno : ∀ x ∉ A, acceptance W ψ x ≤ e) :
    (1-β)*(A.card : ℝ) /
      ((1-β)*(A.card : ℝ)+β*((Fintype.card (Cube n) : ℝ)-A.card)) ≤ e := by
  exact h.compression W A β e hβ hβ1 hA
    (fun g hg => cutoff_complex_restriction A β hβ hprincipal g hg) hyes hno

#print axioms BitCircuit.compression_principal
end AiMath.Quantum
