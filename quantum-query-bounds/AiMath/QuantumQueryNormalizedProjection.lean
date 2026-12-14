module

public import AiMath.QuantumQueryEncodedWalsh
public import AiMath.QuantumQueryProjectionState

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

noncomputable def decodedSubsetLabel (n : ℕ) : SubsetAncilla n ≃ Cube n :=
  (subsetLabel n).trans (cubeSubsetEquiv n).symm

/-- The output of the physical Walsh transform agrees with its explicitly
computed real formula, at every individual input and output coordinate. -/
theorem transformedSubsetAncilla_amplitude (n q : ℕ) (x : Cube n) (a : SubsetAncilla n) :
    (encodedWalshMatrix n *ᵥ
      scheduledAncilla (interrogationSchedule n) (initialSubsetAncilla n q) q x) a =
      (realInterrogationOutput n q x (decodedSubsetLabel n a) : ℂ) := by
  have he := Equiv.sum_comp (subsetLabel n)
    (fun S => (walshMatrix n (subsetLabel n a) S : ℂ)*
      ((walsh S x : ℂ)*(uniformSubsetCoefficient n q S : ℂ)))
  calc
    _ = ∑ b : SubsetAncilla n,(walshMatrix n (subsetLabel n a) (subsetLabel n b) : ℂ)*
        ((walsh (subsetLabel n b) x : ℂ)*(uniformSubsetCoefficient n q (subsetLabel n b) : ℂ)) := by
      simp only [Matrix.mulVec,dotProduct]
      apply Finset.sum_congr rfl
      intro b hb
      rw [uniformSubsetAncilla_final]
      rfl
    _ = ∑ S : Finset (Fin n),(walshMatrix n (subsetLabel n a) S : ℂ)*
        ((walsh S x : ℂ)*(uniformSubsetCoefficient n q S : ℂ)) := he
    _ = _ := by
      simp [realInterrogationOutput,decodedSubsetLabel,walshMatrix,Finset.mul_sum,mul_assoc]

noncomputable def normalizedProjectionAncilla (n q : ℕ) (x : Cube n) (a : SubsetAncilla n) : ℂ :=
  (cutoffKernel n q (decodedSubsetLabel n a) x /
    Real.sqrt ((cutoff n q).card / (2:ℝ)^n) : ℝ)

/-- The interrogation state printed in §2, Pe_x/sqrt(alpha), is produced by
q actual unitary bit-oracle queries, with clean index and minus-answer registers.
All coordinates and both normalization factors are proved, not assumed. -/
theorem normalizedProjectionAncilla_physical (n q : ℕ) :
    PhysicalBitCircuit n (Fintype.card (Finset (Fin n))) q
      (fun x => phaseLift (n := n) (normalizedProjectionAncilla n q x)) := by
  have hh := transformedSubsetAncilla_physical n q
  have he : (fun x => phaseLift (n := n) (encodedWalshMatrix n *ᵥ
      scheduledAncilla (interrogationSchedule n) (initialSubsetAncilla n q) q x)) =
      (fun x => phaseLift (n := n) (normalizedProjectionAncilla n q x)) := by
    funext x
    congr 1
    funext a
    rw [transformedSubsetAncilla_amplitude,realInterrogationOutput_projection_normalized]
    rfl
  rwa [he] at hh

#print axioms normalizedProjectionAncilla_physical
end AiMath.Quantum
