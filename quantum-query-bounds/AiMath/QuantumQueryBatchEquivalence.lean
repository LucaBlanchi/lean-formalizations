module

public import AiMath.QuantumQueryBatchOracle
public import AiMath.QuantumQueryInstrumentUnitary

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

 theorem batchHadamard_unitary_reverse (n q m : ℕ) :
    batchHadamard n q m*(batchHadamard n q m)ᴴ=1 :=
  mul_eq_one_comm.mp (batchHadamard_unitary n q m)

 theorem batchBit_phase_state (n q m : ℕ) (x : Cube n)
    (v : BatchWorkspace n q m → ℂ) :
    batchBitOracle n q m x *ᵥ v =
      batchHadamard n q m *ᵥ (batchPhaseOracle n q m x *ᵥ ((batchHadamard n q m)ᴴ *ᵥ v)) := by
  rw [← batchHadamard_conjugates_bit_batch]
  simp only [Matrix.mulVec_mulVec,← Matrix.mul_assoc]
  have he : batchHadamard n q m*((batchHadamard n q m)ᴴ*batchBitOracle n q m x*batchHadamard n q m)*
      (batchHadamard n q m)ᴴ = batchBitOracle n q m x := by
    calc
      _ = (batchHadamard n q m*(batchHadamard n q m)ᴴ)*batchBitOracle n q m x*
          (batchHadamard n q m*(batchHadamard n q m)ᴴ) := by noncomm_ring
      _ = _ := by rw [batchHadamard_unitary_reverse]; simp
  simp only [← Matrix.mul_assoc] at he
  rw [he]

 theorem batchPhase_bit_state (n q m : ℕ) (x : Cube n)
    (v : BatchWorkspace n q m → ℂ) :
    batchPhaseOracle n q m x *ᵥ v =
      (batchHadamard n q m)ᴴ *ᵥ (batchBitOracle n q m x *ᵥ (batchHadamard n q m *ᵥ v)) := by
  rw [← batchHadamard_conjugates_bit_batch]
  simp only [Matrix.mulVec_mulVec,← Matrix.mul_assoc]

/-- For every actual bit-batch initial state and output instrument there is
an equivalent phase-batch initial state and instrument, simultaneously for
both outputs and every input. -/
theorem bit_batch_to_phase_instrument (n q m : ℕ)
    (v : BatchWorkspace n q m → ℂ) (hv : (∑ j,Complex.normSq (v j))=1)
    (G : BinaryInstrument (BatchWorkspace n q m)) :
    ∃ (w : BatchWorkspace n q m → ℂ) (G' : BinaryInstrument (BatchWorkspace n q m)),
      (∑ j,Complex.normSq (w j))=1 ∧
      (∀ x, (∑ j,Complex.normSq ((G.zero *ᵥ (batchBitOracle n q m x *ᵥ v)) j)) =
        ∑ j,Complex.normSq ((G'.zero *ᵥ (batchPhaseOracle n q m x *ᵥ w)) j)) ∧
      (∀ x, (∑ j,Complex.normSq ((G.one *ᵥ (batchBitOracle n q m x *ᵥ v)) j)) =
        ∑ j,Complex.normSq ((G'.one *ᵥ (batchPhaseOracle n q m x *ᵥ w)) j)) := by
  let H := batchHadamard n q m
  refine ⟨Hᴴ *ᵥ v,G.precomposeUnitary H (batchHadamard_unitary n q m),?_,?_,?_⟩
  · have hh : (Hᴴ)ᴴ*Hᴴ=1 := by simp only [Matrix.conjTranspose_conjTranspose]; exact batchHadamard_unitary_reverse n q m
    exact (unitary_normSq_sum Hᴴ hh v).trans hv
  · intro x
    rw [batchBit_phase_state]
    simp only [BinaryInstrument.precomposeUnitary]
    rw [Matrix.mulVec_mulVec]
  · intro x
    rw [batchBit_phase_state]
    simp only [BinaryInstrument.precomposeUnitary]
    rw [Matrix.mulVec_mulVec]

/-- Conversely every phase-batch state and instrument is realized by a literal
bit batch, with fixed Hadamards absorbed into initial state and final POVM. -/
theorem phase_batch_to_bit_instrument (n q m : ℕ)
    (v : BatchWorkspace n q m → ℂ) (hv : (∑ j,Complex.normSq (v j))=1)
    (G : BinaryInstrument (BatchWorkspace n q m)) :
    ∃ (w : BatchWorkspace n q m → ℂ) (G' : BinaryInstrument (BatchWorkspace n q m)),
      (∑ j,Complex.normSq (w j))=1 ∧
      (∀ x, (∑ j,Complex.normSq ((G.zero *ᵥ (batchPhaseOracle n q m x *ᵥ v)) j)) =
        ∑ j,Complex.normSq ((G'.zero *ᵥ (batchBitOracle n q m x *ᵥ w)) j)) ∧
      (∀ x, (∑ j,Complex.normSq ((G.one *ᵥ (batchPhaseOracle n q m x *ᵥ v)) j)) =
        ∑ j,Complex.normSq ((G'.one *ᵥ (batchBitOracle n q m x *ᵥ w)) j)) := by
  let H := batchHadamard n q m
  have hH : (Hᴴ)ᴴ*Hᴴ=1 := by
    simp only [Matrix.conjTranspose_conjTranspose]
    exact batchHadamard_unitary_reverse n q m
  refine ⟨H *ᵥ v,G.precomposeUnitary Hᴴ hH,?_,?_,?_⟩
  · exact (unitary_normSq_sum H (batchHadamard_unitary n q m) v).trans hv
  · intro x
    rw [batchPhase_bit_state]
    simp only [BinaryInstrument.precomposeUnitary]
    rw [Matrix.mulVec_mulVec]
  · intro x
    rw [batchPhase_bit_state]
    simp only [BinaryInstrument.precomposeUnitary]
    rw [Matrix.mulVec_mulVec]

#print axioms bit_batch_to_phase_instrument
end AiMath.Quantum
