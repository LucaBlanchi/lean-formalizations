module

public import AiMath.QuantumQueryPhysicalMeasurement
public import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

/-- Absorb any input-independent unitary into the final binary instrument. -/
noncomputable def BinaryInstrument.precomposeUnitary {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : BinaryInstrument κ) (U : Matrix κ κ ℂ) (hU : Uᴴ*U=1) : BinaryInstrument κ where
  zero := G.zero*U
  one := G.one*U
  complete := by
    simp only [Matrix.conjTranspose_mul]
    calc
      Uᴴ*G.zeroᴴ*(G.zero*U)+Uᴴ*G.oneᴴ*(G.one*U) =
          Uᴴ*(G.zeroᴴ*G.zero+G.oneᴴ*G.one)*U := by noncomm_ring
      _ = 1 := by rw [G.complete,Matrix.mul_one,hU]

 theorem precomposeUnitary_mass {κ : Type*} [Fintype κ] [DecidableEq κ]
    (W U : Matrix κ κ ℂ) (v : κ → ℂ) :
    (∑ j,Complex.normSq (((W*U) *ᵥ v) j)) =
      ∑ j,Complex.normSq ((W *ᵥ (U *ᵥ v)) j) := by
  rw [Matrix.mulVec_mulVec]

end AiMath.Quantum
