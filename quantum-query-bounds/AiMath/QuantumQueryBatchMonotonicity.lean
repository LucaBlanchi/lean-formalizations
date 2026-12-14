module

public import AiMath.QuantumQueryBatchPadding
public import AiMath.QuantumQueryBatchAverage
public import AiMath.QuantumQueryTheorem2Bounds

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

/-- Increasing the query budget preserves the entire output distribution of
any actual simultaneous bit-query algorithm. The construction uses the proved
canonical characterization and a valid isometric zero-padding extension. -/
theorem bit_batch_query_padding {n q r m : ℕ} (hqr : q≤r)
    (v : BatchWorkspace n q m → ℂ) (hv : (∑ j,Complex.normSq (v j))=1)
    (G : BinaryInstrument (BatchWorkspace n q m)) :
    ∃ (k : ℕ) (_hk : 0<k) (w : BatchWorkspace n r k → ℂ)
      (_hw : (∑ j,Complex.normSq (w j))=1) (H : BinaryInstrument (BatchWorkspace n r k)),
        ∀ x,batchOutputMass false G.zero v x=batchOutputMass false H.zero w x := by
  obtain ⟨u,E,hu0,hu,hE,hEc,hp⟩ := bit_batch_canonical_measurement n q m v hv G
  obtain ⟨u',E',hu0',hu',hE',hEc',hp'⟩ := canonical_query_padding hqr u hu0 hu E hE hEc
  obtain ⟨k,hk,w,hw,H,hH⟩ := canonical_parallel_measurement_realized n r u' hu' E' hE' hEc'
  exact ⟨k,hk,w,hw,H,fun x => (hp x).trans ((hp' x).symm.trans (hH x).symm)⟩

 theorem batchWrong_eq_of_zero_mass_eq {n q r m k : ℕ} (f : Cube n → Bool)
    (v : BatchWorkspace n q m → ℂ) (hv : (∑ j,Complex.normSq (v j))=1)
    (G : BinaryInstrument (BatchWorkspace n q m))
    (w : BatchWorkspace n r k → ℂ) (hw : (∑ j,Complex.normSq (w j))=1)
    (H : BinaryInstrument (BatchWorkspace n r k))
    (hp : ∀ x,batchOutputMass false G.zero v x=batchOutputMass false H.zero w x) (x : Cube n) :
    batchWrongProbability false f G v x=batchWrongProbability false f H w x := by
  have hq := batchOutputMass_bit_sum_one n q m v hv G x
  have hr := batchOutputMass_bit_sum_one n r k w hw H x
  cases hf : f x with
  | true => simpa [batchWrongProbability,hf] using hp x
  | false =>
    simp only [batchWrongProbability,hf,Bool.false_eq_true,ite_false]
    linarith [hp x]

 theorem parallelFeasibleErrors_mono {n q r : ℕ} (hqr : q≤r) (f : Cube n → Bool) :
    parallelFeasibleErrors false n q f ⊆ parallelFeasibleErrors false n r f := by
  rintro e ⟨he,m,hm,v,hv,G,herr⟩
  obtain ⟨k,hk,w,hw,H,hp⟩ := bit_batch_query_padding hqr v hv G
  refine ⟨he,k,hk,w,hw,H,fun x => ?_⟩
  rw [← batchWrong_eq_of_zero_mass_eq f v hv G w hw H hp x]
  exact herr x

 theorem parallelAverageFeasibleErrors_mono {n q r : ℕ} (hqr : q≤r) (f : Cube n → Bool) :
    parallelAverageFeasibleErrors false n q f ⊆ parallelAverageFeasibleErrors false n r f := by
  rintro e ⟨he,m,hm,v,hv,G,herr⟩
  obtain ⟨k,hk,w,hw,H,hp⟩ := bit_batch_query_padding hqr v hv G
  refine ⟨he,k,hk,w,hw,H,?_⟩
  have hs : (∑ x,batchWrongProbability false f G v x)=
      ∑ x,batchWrongProbability false f H w x :=
    Finset.sum_congr rfl (fun x _ => batchWrong_eq_of_zero_mass_eq f v hv G w hw H hp x)
  rwa [← hs]

 theorem parallelError_antitone (n : ℕ) (f : Cube n → Bool) : Antitone (fun q => parallelError n q f) := by
  intro q r hqr
  apply le_csInf (parallelFeasibleErrors_nonempty n q f)
  intro e he
  exact csInf_le (parallelFeasibleErrors_bddBelow false n r f) (parallelFeasibleErrors_mono hqr f he)

 theorem parallelAverageError_antitone (n : ℕ) (f : Cube n → Bool) : Antitone (fun q => parallelAverageError n q f) := by
  intro q r hqr
  apply le_csInf (parallelAverageFeasibleErrors_nonempty n q f)
  intro e he
  exact csInf_le (parallelAverageFeasibleErrors_bddBelow false n r f) (parallelAverageFeasibleErrors_mono hqr f he)

 theorem worstParallelError_antitone (n : ℕ) : Antitone (fun q => worstParallelError n q) := by
  intro q r hqr
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨f,rfl⟩
  exact (parallelError_antitone n f hqr).trans (parallelError_le_worstParallelError n q f)

#print axioms worstParallelError_antitone
end AiMath.Quantum
