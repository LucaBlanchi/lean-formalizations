module

public import AiMath.QuantumQueryAncillaUnitary

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators Kronecker
open Matrix

/-- Lift an arbitrary complete ancillary measurement to the whole physical
workspace without observing the index and answer registers. -/
noncomputable def BinaryInstrument.ancillaLift {n m : ℕ} (G : BinaryInstrument (Fin m)) :
    BinaryInstrument (QueryWorkspace n m) where
  zero := ancillaMatrix G.zero
  one := ancillaMatrix G.one
  complete := by
    simp only [ancillaMatrix,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
    simp only [Matrix.one_mul]
    rw [← Matrix.add_kronecker,G.complete]
    simp

/-- The extra physical registers do not change the ancillary measurement
probabilities, including on an input-dependent state. -/
theorem ancillaLift_acceptance {n m : ℕ} (W : Matrix (Fin m) (Fin m) ℂ)
    (v : Cube n → Fin m → ℂ) (x : Cube n) :
    acceptance (ancillaMatrix (n := n) W) (fun x => phaseLift (n := n) (v x)) x =
      ∑ a,Complex.normSq ((W *ᵥ v x) a) := by
  unfold acceptance
  rw [mix_ancillaMatrix]
  exact phaseLift_normSq _

#print axioms ancillaLift_acceptance
end AiMath.Quantum
