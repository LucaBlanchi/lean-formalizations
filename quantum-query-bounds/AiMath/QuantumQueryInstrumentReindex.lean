module

public import AiMath.QuantumQueryPhysicalMeasurement

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

noncomputable def BinaryInstrument.reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (G : BinaryInstrument κ) (e : ι ≃ κ) : BinaryInstrument ι where
  zero := G.zero.submatrix e e
  one := G.one.submatrix e e
  complete := by
    simp only [Matrix.conjTranspose_submatrix]
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
    change (G.zeroᴴ*G.zero+G.oneᴴ*G.one).submatrix e e=1
    rw [G.complete]
    exact Matrix.submatrix_one_equiv e

/-- Relabeling the finite computational basis preserves Born probabilities. -/
theorem reindex_measurement_mass {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (W : Matrix κ κ ℂ) (e : ι ≃ κ) (v : κ → ℂ) :
    (∑ i,Complex.normSq ((W.submatrix e e *ᵥ (v ∘ e)) i)) =
      ∑ j,Complex.normSq ((W *ᵥ v) j) := by
  have hv : (v ∘ e) ∘ e.symm = v := by ext j; simp
  rw [Matrix.submatrix_mulVec_equiv,hv]
  exact Equiv.sum_comp e (fun j => Complex.normSq ((W *ᵥ v) j))

#print axioms reindex_measurement_mass
end AiMath.Quantum
