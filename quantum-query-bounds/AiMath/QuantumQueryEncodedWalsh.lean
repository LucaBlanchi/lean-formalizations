module

public import AiMath.QuantumQueryUniformStates
public import AiMath.QuantumQueryAncillaUnitary

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

noncomputable def complexWalshMatrix (n : ℕ) :
    Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ :=
  (walshMatrix n).map Complex.ofReal

 theorem complexWalshMatrix_unitary (n : ℕ) :
    (complexWalshMatrix n)ᴴ*complexWalshMatrix n=1 := by
  ext S T
  have hh := congrArg Complex.ofReal
    (congrArg (fun M : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ => M S T)
      (walshMatrix_orthogonal n))
  by_cases h : S=T <;>
    simpa [complexWalshMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,h] using hh

/-- The same Walsh unitary, expressed on the physical Fin-m ancillary register. -/
noncomputable def encodedWalshMatrix (n : ℕ) :
    Matrix (SubsetAncilla n) (SubsetAncilla n) ℂ :=
  (complexWalshMatrix n).submatrix (subsetLabel n) (subsetLabel n)

 theorem encodedWalshMatrix_unitary (n : ℕ) :
    (encodedWalshMatrix n)ᴴ*encodedWalshMatrix n=1 := by
  simp only [encodedWalshMatrix,Matrix.conjTranspose_submatrix]
  rw [Matrix.submatrix_mul_equiv,complexWalshMatrix_unitary]
  exact Matrix.submatrix_one_equiv (subsetLabel n)

/-- A physical interrogation circuit followed by the genuine normalized Walsh
unitary. The ancillary amplitude formula is identified in the next step. -/
theorem transformedSubsetAncilla_physical (n q : ℕ) :
    PhysicalBitCircuit n (Fintype.card (Finset (Fin n))) q
      (fun x => phaseLift (n := n) (encodedWalshMatrix n *ᵥ
        scheduledAncilla (interrogationSchedule n) (initialSubsetAncilla n q) q x)) := by
  exact PhysicalBitCircuit.ancilla_mix
    (fun x => scheduledAncilla (interrogationSchedule n) (initialSubsetAncilla n q) q x)
    (uniformSubsetAncilla_physical n q) (encodedWalshMatrix n) (encodedWalshMatrix_unitary n)

#print axioms transformedSubsetAncilla_physical
end AiMath.Quantum
