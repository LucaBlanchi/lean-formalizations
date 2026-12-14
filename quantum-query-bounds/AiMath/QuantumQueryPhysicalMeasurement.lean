module

public import AiMath.QuantumQueryPhysical

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

/-- The Born mass after an arbitrary linear measurement operator is its Gram
quadratic form. No unitarity hypothesis is needed here. -/
theorem normSq_sum_gram {κ : Type*} [Fintype κ]
    (W : Matrix κ κ ℂ) (v : κ → ℂ) :
    ((∑ j,Complex.normSq ((W *ᵥ v) j) : ℝ) : ℂ) =
      star v ⬝ᵥ ((Wᴴ*W) *ᵥ v) := by
  calc
    _ = star (W *ᵥ v) ⬝ᵥ (W *ᵥ v) := by
      simp [dotProduct,Complex.normSq_eq_conj_mul_self]
    _ = _ := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec]

 theorem BinaryInstrument.mass_conservation {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : BinaryInstrument κ) (v : κ → ℂ) :
    (∑ j,Complex.normSq ((G.zero *ᵥ v) j)) +
      (∑ j,Complex.normSq ((G.one *ᵥ v) j)) = ∑ j,Complex.normSq (v j) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,normSq_sum_gram,normSq_sum_gram]
  rw [← dotProduct_add, ← Matrix.add_mulVec,G.complete,Matrix.one_mulVec]
  simp [dotProduct,Complex.normSq_eq_conj_mul_self]

 theorem PhysicalBitCircuit.output_probabilities {n m q : ℕ}
    {ψ : Cube n → QueryWorkspace n m → ℂ} (h : PhysicalBitCircuit n m q ψ)
    (G : BinaryInstrument (QueryWorkspace n m)) (x : Cube n) :
    acceptance G.zero ψ x + acceptance G.one ψ x = 1 := by
  exact (G.mass_conservation (ψ x)).trans (h.normalized x)

 theorem acceptance_nonneg {n : ℕ} {κ : Type*} [Fintype κ]
    (W : κ → κ → ℂ) (ψ : Cube n → κ → ℂ) (x : Cube n) :
    0 ≤ acceptance W ψ x :=
  Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

 theorem PhysicalBitCircuit.output_probabilities_mem_unitInterval {n m q : ℕ}
    {ψ : Cube n → QueryWorkspace n m → ℂ} (h : PhysicalBitCircuit n m q ψ)
    (G : BinaryInstrument (QueryWorkspace n m)) (x : Cube n) :
    acceptance G.zero ψ x ∈ Set.Icc (0:ℝ) 1 ∧
      acceptance G.one ψ x ∈ Set.Icc (0:ℝ) 1 := by
  have hz := acceptance_nonneg G.zero ψ x
  have ho := acceptance_nonneg G.one ψ x
  have hc := h.output_probabilities G x
  exact ⟨⟨hz,by linarith⟩,⟨ho,by linarith⟩⟩

#print axioms PhysicalBitCircuit.output_probabilities
end AiMath.Quantum
