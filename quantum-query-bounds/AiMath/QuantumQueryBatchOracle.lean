module

public import AiMath.QuantumQueryBatchHadamard
public import AiMath.QuantumQueryPhysical
public import Mathlib.Data.Matrix.Block

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

abbrev BatchControl (n q m : ℕ) := Fin m × (Fin q → Option (Fin n))
/-- q answer bits together with a finite ancillary register and all q indices. -/
abbrev BatchWorkspace (n q m : ℕ) := Cube q × BatchControl n q m

noncomputable def batchHadamard (n q m : ℕ) :
    Matrix (BatchWorkspace n q m) (BatchWorkspace n q m) ℂ :=
  Matrix.blockDiagonal (fun _ : BatchControl n q m => answerWalsh q)

/-- One literal simultaneous batch: all q answer bits are XORed with their
selected input bits, while the entire index tuple and ancilla are unchanged. -/
noncomputable def batchBitOracle (n q m : ℕ) (x : Cube n) :
    Matrix (BatchWorkspace n q m) (BatchWorkspace n q m) ℂ :=
  Matrix.blockDiagonal (fun c : BatchControl n q m => answerTranslation (queriedAnswerWord c.2 x))

noncomputable def batchPhaseOracle (n q m : ℕ) (x : Cube n) :
    Matrix (BatchWorkspace n q m) (BatchWorkspace n q m) ℂ :=
  Matrix.diagonal (fun j => (walsh (batchFrequency j.2.2 j.1) x : ℂ))

 theorem batchHadamard_unitary (n q m : ℕ) :
    (batchHadamard n q m)ᴴ*batchHadamard n q m=1 := by
  simp only [batchHadamard,Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul]
  simp only [answerWalsh_unitary]
  exact Matrix.blockDiagonal_one

 theorem answerTranslation_unitary {q : ℕ} (z : Cube q) :
    (answerTranslation z)ᴴ*answerTranslation z=1 := by
  simp only [answerTranslation,Matrix.conjTranspose_permMatrix,← Matrix.permMatrix_mul]
  simp

 theorem batchBitOracle_unitary (n q m : ℕ) (x : Cube n) :
    (batchBitOracle n q m x)ᴴ*batchBitOracle n q m x=1 := by
  simp only [batchBitOracle,Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul]
  simp only [answerTranslation_unitary]
  exact Matrix.blockDiagonal_one

/-- Exact, proved bit-batch / phase-batch equivalence on the entire workspace,
not just on the particular input state used for an upper bound. -/
theorem batchHadamard_conjugates_bit_batch (n q m : ℕ) (x : Cube n) :
    (batchHadamard n q m)ᴴ*batchBitOracle n q m x*batchHadamard n q m =
      batchPhaseOracle n q m x := by
  simp only [batchHadamard,batchBitOracle,Matrix.blockDiagonal_conjTranspose,
    ← Matrix.blockDiagonal_mul,answerWalsh_conjugates_bit_batch_frequency]
  rw [Matrix.blockDiagonal_diagonal]
  rfl

 theorem blockDiagonal_mulVec_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (M : κ → Matrix ι ι ℂ) (v : ι×κ → ℂ) (i : ι) (c : κ) :
    (Matrix.blockDiagonal M *ᵥ v) (i,c) = (M c *ᵥ (fun j => v (j,c))) i := by
  simp only [Matrix.mulVec,dotProduct]
  rw [Fintype.sum_prod_type]
  simp only [Matrix.blockDiagonal_apply,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

/-- This action formula makes explicit that the oracle is a simultaneous
standard bit batch; the Hadamard equivalence above does not define it by fiat. -/
theorem batchBitOracle_action (n q m : ℕ) (x : Cube n)
    (v : BatchWorkspace n q m → ℂ) (b : Cube q) (c : BatchControl n q m) :
    (batchBitOracle n q m x *ᵥ v) (b,c) =
      v (cubeTranslate (queriedAnswerWord c.2 x) b,c) := by
  rw [batchBitOracle,blockDiagonal_mulVec_apply,answerTranslation,Matrix.permMatrix_mulVec]
  rfl

 theorem batchPhaseOracle_action (n q m : ℕ) (x : Cube n)
    (v : BatchWorkspace n q m → ℂ) (j : BatchWorkspace n q m) :
    (batchPhaseOracle n q m x *ᵥ v) j =
      (walsh (batchFrequency j.2.2 j.1) x : ℂ)*v j := by
  simp [batchPhaseOracle,Matrix.mulVec_diagonal]

#print axioms batchHadamard_conjugates_bit_batch
#print axioms batchBitOracle_action
end AiMath.Quantum
