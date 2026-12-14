module

public import AiMath.QuantumQueryTargets
public import AiMath.QuantumQueryCompressionPrincipal

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

/-- Compression for the actual optimal physical worst-input error. The query
budget is at most q; the low-degree inclusion handles circuits using fewer
queries without pretending the physical oracle can be padded freely. -/
theorem quantumError_compression (n q : ℕ) (A : Finset (Cube n)) (β : ℝ)
    (hβ : 0 ≤ β) (hβ1 : β < 1) (hA : A.Nonempty)
    (hprincipal : ∀ v : Cube n → ℝ, (∀ x ∉ A, v x=0) →
      v ⬝ᵥ (cutoffMatrix n q *ᵥ v) ≤ β * (v ⬝ᵥ v)) :
    (1-β)*(A.card : ℝ) /
      ((1-β)*(A.card : ℝ)+β*((Fintype.card (Cube n) : ℝ)-A.card)) ≤
        quantumError n q (fun x => decide (x ∈ A)) := by
  apply le_csInf (quantumFeasibleErrors_nonempty n q _)
  rintro e ⟨he,m,r,hm,hr,ψ,hψ,G,herr⟩
  obtain ⟨a,ha,haeq⟩ := hψ.toBitCircuit.acceptance_sos G.one
  have hmass : (∑ x ∈ A, acceptance G.one ψ x) ≤ β * ∑ x,acceptance G.one ψ x := by
    have hh := sos_restriction_mass A β a (fun j => fourierSpace_mono hr (ha j))
      (fun g hg => cutoff_complex_restriction A β hβ hprincipal g hg)
    simpa only [haeq] using hh
  apply compression_of_restriction A (acceptance G.one ψ) β e hβ hβ1 hA hmass
  · intro x hx
    have hh := herr x
    have hc := hψ.output_probabilities G x
    simp only [decide_eq_true hx,ite_true] at hh
    linarith
  · intro x hx
    have hh := herr x
    simpa [hx] using hh

#print axioms quantumError_compression
end AiMath.Quantum
