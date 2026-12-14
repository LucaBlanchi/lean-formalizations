module

public import AiMath.QuantumQueryBatchTargets
public import AiMath.QuantumQueryBatchGrouping

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

abbrev CanonicalBatchDimension (n q : ℕ) := Fintype.card (BatchFrequencyIndex n q)

/-- A concrete query-basis word for each retained character. The ancilla stores
its label, all answer phase bits are active, and the index list is padded. -/
noncomputable def canonicalBatchCode (n q : ℕ) (S : BatchFrequencyIndex n q) :
    BatchWorkspace n q (CanonicalBatchDimension n q) :=
  (fun _ => true,((Fintype.equivFin (BatchFrequencyIndex n q)) S,
    fun r => subsetSchedule S.1 r.val))

 theorem canonicalBatchCode_injective (n q : ℕ) : Function.Injective (canonicalBatchCode n q) := by
  intro S T h
  have hh := congrArg (fun j : BatchWorkspace n q (CanonicalBatchDimension n q) => j.2.1) h
  exact (Fintype.equivFin (BatchFrequencyIndex n q)).injective hh

 theorem canonicalBatchCode_frequency (n q : ℕ) (S : BatchFrequencyIndex n q) :
    batchFrequency (canonicalBatchCode n q S).2.2 (canonicalBatchCode n q S).1 = S.1 := by
  apply (walsh_linearIndependent n).injective
  funext x
  change walsh (batchFrequency (canonicalBatchCode n q S).2.2 (canonicalBatchCode n q S).1) x = walsh S.1 x
  rw [← batchPhase_eq_walsh]
  simp only [canonicalBatchCode,activeBatchIndex,ite_true]
  rw [Fin.prod_univ_eq_prod_range (fun r => optionPhase (subsetSchedule S.1 r) x) q]
  exact subsetSchedule_phase S.1 (by simpa [cutoff] using S.2) x

/-- Isometric inclusion of canonical character coordinates into an actual
parallel query-basis space. -/
noncomputable def canonicalBatchEmbedding (n q : ℕ) :
    Matrix (BatchWorkspace n q (CanonicalBatchDimension n q)) (BatchFrequencyIndex n q) ℂ :=
  fun j S => if j=canonicalBatchCode n q S then 1 else 0

 theorem canonicalBatchEmbedding_isometry (n q : ℕ) :
    (canonicalBatchEmbedding n q)ᴴ*canonicalBatchEmbedding n q=1 := by
  ext S T
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,canonicalBatchEmbedding]
  by_cases h : S=T
  · subst T
    simp
  · have hc : canonicalBatchCode n q S≠canonicalBatchCode n q T :=
      fun hh => h (canonicalBatchCode_injective n q hh)
    have hz : (∑ j,star (if j=canonicalBatchCode n q S then (1:ℂ) else 0)*
        (if j=canonicalBatchCode n q T then 1 else 0))=0 := by
      apply Finset.sum_eq_zero
      intro j hj
      by_cases hs : j=canonicalBatchCode n q S
      · subst j; simp [hc]
      · simp [hs]
    simpa [Matrix.one_apply,h] using hz

 theorem canonicalBatchEmbedding_intertwines (n q : ℕ) (x : Cube n) :
    batchPhaseOracle n q (CanonicalBatchDimension n q) x*canonicalBatchEmbedding n q =
      canonicalBatchEmbedding n q*Matrix.diagonal (fun S : BatchFrequencyIndex n q => (walsh S.1 x : ℂ)) := by
  ext j S
  simp only [batchPhaseOracle,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases hj : j=canonicalBatchCode n q S
  · subst j
    simp [canonicalBatchEmbedding,canonicalBatchCode_frequency]
  · simp [canonicalBatchEmbedding,hj]

/-- Every canonical weighted character state is physically obtained by one
literal phase batch, from a normalized query-basis superposition. -/
theorem canonicalBatchEmbedding_state (n q : ℕ) (u : BatchFrequencyIndex n q → ℝ) (x : Cube n) :
    batchPhaseOracle n q (CanonicalBatchDimension n q) x *ᵥ
      (canonicalBatchEmbedding n q *ᵥ (fun S => (u S : ℂ))) =
      canonicalBatchEmbedding n q *ᵥ (fun S => (u S*walsh S.1 x : ℂ)) := by
  rw [Matrix.mulVec_mulVec,canonicalBatchEmbedding_intertwines,← Matrix.mulVec_mulVec]
  congr 1
  ext S
  simp [Matrix.mulVec_diagonal,mul_comm]

#print axioms canonicalBatchCode_frequency
#print axioms canonicalBatchEmbedding_state
end AiMath.Quantum
