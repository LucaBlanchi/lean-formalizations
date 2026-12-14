module

public import AiMath.QuantumHammingMatchedPreparation
public import AiMath.QuantumHammingPreparationFlags
public import AiMath.QuantumHammingWordFamily

@[expose] public section

namespace AiMath.Quantum.Hamming
open Cslib Cslib.Quantum PaperLib.QueryComplexity
open Papers.arxiv_2608_00741
attribute [local instance] Classical.propDecidable

/-- The capped matched step with a genuine fresh success flag. Failed
amplitudes are retained in the flag-zero slice. The ancilla and flag are
separate registers; copying only the AA ancilla would be incorrect. -/
theorem matched_flagged_step_exists (n:ℕ) (hn:0<n) (c η:ℝ)
    (hc:0<c) (hc1:c≤1) (hη:0≤η) (hηC:η≤c/4) :
    ∃m:ℕ,∀βhat:ℝ,c≤βhat→
      ∃P:BitUnitaryWord n (Bool×PreparationPort n),P.queries=2*m+1 ∧
        ∀x j (hj:j<min (colorSet x false).card (colorSet x true).card),
        |radialBeta n j x-βhat|≤η→
        ∃z:EuclideanSpace ℂ (Bool×PreparationPort n),∃amp:ℝ,
          P.run x (canonicalWordEmbedding hn
            (prodState (ket false) (preparationRadialState n j x false true)))=
            canonicalWordEmbedding hn z ∧
          condState true z=(amp:ℂ) •preparationRadialState n (j+1) x true true ∧
          0<amp ∧amp≤1 ∧1-amp≤(Real.pi^2/(2*c^2))*η^2 := by
  obtain ⟨m,hm⟩:=matched_preparation_exists n hn c η hc hc1 hη hηC
  refine ⟨m,fun βhat hhat=>?_⟩
  obtain ⟨A,hA,hAr⟩:=hm βhat hhat
  let L:=BitUnitaryWord.family (fun _:Bool=>A) (2*m+1)
  obtain ⟨B,hB,hBr⟩:=canonical_free_word_exists hn (flaggedPreparation n)
  refine ⟨L.andThen B,?_,fun x j hj hclose=>?_⟩
  · change (2*m+1)+B.queries=2*m+1
    omega
  · obtain ⟨z,amp,hAz,hproj,hamp⟩:=hAr x j hj hclose
    refine ⟨flaggedPreparation n (prodState (ket false) z),amp,?_,?_,hamp⟩
    · rw [BitUnitaryWord.run_andThen]
      change B.run x ((BitUnitaryWord.family (fun _:Bool=>A) (2*m+1)).run x
        (canonicalWordEmbedding hn (prodState (ket false) (preparationRadialState n j x false true))))=_
      rw [←wordFamily_canonicalEncoding hn false (preparationRadialState n j x false true),
        BitUnitaryWord.run_family _ _ (fun _=>hA),hAz,wordFamily_canonicalEncoding hn false z,hBr]
    · exact flaggedPreparation_pass_slice n (j+1) x z (amp:ℂ) hproj

#print axioms matched_flagged_step_exists
end AiMath.Quantum.Hamming
