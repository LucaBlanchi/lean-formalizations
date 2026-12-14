module

public import AiMath.QuantumQueryBatchGrouping
public import AiMath.QuantumQueryEncodedWalsh
public import AiMath.QuantumCubePairing
public import Mathlib.LinearAlgebra.Matrix.Permutation

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

 theorem walsh_cubeTranslate {n : ℕ} (S : Finset (Fin n)) (z x : Cube n) :
    walsh S (cubeTranslate z x) = walsh S x*walsh S z := by
  simp only [walsh,cubeTranslate,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hs : i ∈ S
  · cases hx : x i <;> cases hz : z i <;> simp [hs,hx,hz,bitSign]
  · simp [hs]

/-- The q-answer-register Hadamard, with explicit Boolean computational labels. -/
noncomputable def answerWalsh (q : ℕ) : Matrix (Cube q) (Cube q) ℂ :=
  (complexWalshMatrix q).submatrix (cubeSubsetEquiv q) (cubeSubsetEquiv q)

 theorem answerWalsh_unitary (q : ℕ) : (answerWalsh q)ᴴ*answerWalsh q=1 := by
  simp only [answerWalsh,Matrix.conjTranspose_submatrix]
  rw [Matrix.submatrix_mul_equiv,complexWalshMatrix_unitary]
  exact Matrix.submatrix_one_equiv (cubeSubsetEquiv q)

 theorem answerWalsh_apply (q : ℕ) (b c : Cube q) :
    answerWalsh q b c =
      ((Real.sqrt ((2:ℝ)^q))⁻¹*walsh (cubeSubsetEquiv q c) b : ℝ) := by
  simp [answerWalsh,complexWalshMatrix,walshMatrix]

 def cubeTranslationEquiv {q : ℕ} (z : Cube q) : Equiv.Perm (Cube q) :=
  Function.Involutive.toPerm (cubeTranslate z) (by
    intro b
    funext r
    cases hb : b r <;> cases hz : z r <;> simp [cubeTranslate,hb,hz])

 noncomputable def answerTranslation {q : ℕ} (z : Cube q) : Matrix (Cube q) (Cube q) ℂ :=
  (cubeTranslationEquiv z).permMatrix ℂ

/-- Translation of the computational answer bits has Walsh characters as an
actual eigenbasis. This is the bit-oracle to phase-oracle bridge. -/
theorem answerWalsh_translation_eigen {q : ℕ} (z : Cube q) :
    answerTranslation z*answerWalsh q =
      answerWalsh q*Matrix.diagonal (fun c => (walsh (cubeSubsetEquiv q c) z : ℂ)) := by
  ext b c
  change (answerTranslation z *ᵥ (fun r => answerWalsh q r c)) b = _
  rw [answerTranslation,Matrix.permMatrix_mulVec]
  simp only [Function.comp_apply,Matrix.mul_diagonal,answerWalsh_apply]
  change (((Real.sqrt ((2:ℝ)^q))⁻¹*walsh (cubeSubsetEquiv q c) (cubeTranslate z b) : ℝ) : ℂ) = _
  rw [walsh_cubeTranslate]
  simp only [Complex.ofReal_mul]
  ring

 theorem answerWalsh_conjugates_bit_batch {q : ℕ} (z : Cube q) :
    (answerWalsh q)ᴴ*answerTranslation z*answerWalsh q =
      Matrix.diagonal (fun c => (walsh (cubeSubsetEquiv q c) z : ℂ)) := by
  rw [Matrix.mul_assoc,answerWalsh_translation_eigen,← Matrix.mul_assoc,answerWalsh_unitary,Matrix.one_mul]

/-- The q input bits selected by a fixed batch of query indices. -/
def queriedAnswerWord {n q : ℕ} (index : Fin q → Option (Fin n)) (x : Cube n) : Cube q :=
  fun r => Option.casesOn (motive := fun _ => Bool) (index r) false x

 theorem answerWord_character_is_batchPhase {n q : ℕ}
    (index : Fin q → Option (Fin n)) (answer : Cube q) (x : Cube n) :
    walsh (cubeSubsetEquiv q answer) (queriedAnswerWord index x) =
      ∏ r : Fin q,optionPhase (activeBatchIndex index answer r) x := by
  simp only [walsh]
  apply Finset.prod_congr rfl
  intro r hr
  cases ha : answer r <;> cases hi : index r <;>
    simp [cubeSubsetEquiv,queriedAnswerWord,activeBatchIndex,optionPhase,bitSign,ha,hi]

/-- Conjugating all answer registers by their normalized Hadamards changes a
literal simultaneous bit batch to the frequency-phase batch used in grouping. -/
theorem answerWalsh_conjugates_bit_batch_frequency {n q : ℕ}
    (index : Fin q → Option (Fin n)) (x : Cube n) :
    (answerWalsh q)ᴴ*answerTranslation (queriedAnswerWord index x)*answerWalsh q =
      Matrix.diagonal (fun answer => (walsh (batchFrequency index answer) x : ℂ)) := by
  rw [answerWalsh_conjugates_bit_batch]
  congr 1
  funext answer
  rw [answerWord_character_is_batchPhase,batchPhase_eq_walsh]

#print axioms answerWalsh_conjugates_bit_batch_frequency
end AiMath.Quantum
