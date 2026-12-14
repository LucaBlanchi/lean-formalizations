module

public import AiMath.QuantumQueryPhysicalMeasurement
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators MatrixOrder ComplexOrder
open Matrix

/-- Every finite two-outcome complex POVM has the instrument representation
used by the physical query model. This uses a proved C*-algebra Gram
factorization, not an assumed square-root oracle. -/
theorem binaryInstrument_of_povm {κ : Type*} [Fintype κ] [DecidableEq κ]
    (E : Matrix κ κ ℂ) (hE : E.PosSemidef) (hE' : (1-E).PosSemidef) :
    ∃ G : BinaryInstrument κ,
      G.oneᴴ*G.one=E ∧ G.zeroᴴ*G.zero=1-E := by
  obtain ⟨W1,h1⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE.nonneg
  obtain ⟨W0,h0⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE'.nonneg
  have h1' : W1ᴴ*W1=E := by simpa [Matrix.star_eq_conjTranspose] using h1.symm
  have h0' : W0ᴴ*W0=1-E := by simpa [Matrix.star_eq_conjTranspose] using h0.symm
  refine ⟨⟨W0,W1,?_⟩,h1',h0'⟩
  rw [h0',h1']
  abel

/-- The factorized instrument has exactly the probabilities of the original
POVM on every input state, with no restriction that states be real. -/
theorem binaryInstrument_of_povm_probabilities {κ : Type*} [Fintype κ] [DecidableEq κ]
    (E : Matrix κ κ ℂ) (hE : E.PosSemidef) (hE' : (1-E).PosSemidef) :
    ∃ G : BinaryInstrument κ, ∀ v : κ → ℂ,
      (((∑ j,Complex.normSq ((G.one *ᵥ v) j)) : ℝ) : ℂ) = star v ⬝ᵥ (E *ᵥ v) ∧
      (((∑ j,Complex.normSq ((G.zero *ᵥ v) j)) : ℝ) : ℂ) = star v ⬝ᵥ ((1-E) *ᵥ v) := by
  obtain ⟨G,h1,h0⟩ := binaryInstrument_of_povm E hE hE'
  refine ⟨G,fun v => ?_⟩
  constructor
  · rw [normSq_sum_gram,h1]
  · rw [normSq_sum_gram,h0]

#print axioms binaryInstrument_of_povm_probabilities
end AiMath.Quantum
