module

public import AiMath.QuantumHammingPacketEmbedding
public import AiMath.QuantumHammingPreparationCoin

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
open Cslib Cslib.Quantum PaperLib.QueryComplexity
open Papers.arxiv_2608_00741
attribute [local instance] Classical.propDecidable

noncomputable def estimatedChiPacket (n:ℕ) (bhat:ℝ) (coeff:Fin (n+1) → ℝ) (x:Cube n) :
    EuclideanSpace ℂ (MatchingWalkPort n) :=
  ∑t,(coeff t:ℂ) •((chiUp n bhat t.val:ℂ) •matchingRadialPhysicalState n t.val x true+
    (chiDown n bhat t.val:ℂ) •matchingRadialPhysicalState n t.val x false)

/-- The free coin gate uses only the known bias estimate and the stored
matching cardinality. The physical unitary is defined on all matchings,
including those outside the estimated physical domain by a safe default. -/
theorem estimated_coin_packet_word (n L:ℕ) (hn:0<n) (bhat:ℝ) :
    ∃R:BitUnitaryWord n (FullPreparationPort n L),R.queries=0 ∧
      ∀coeff:Fin (n+1) → ℝ,
        (∀t,coeff t≠0 → 0<(n:ℝ)-2*t.val ∧|bhat|<(n:ℝ)-2*t.val) → ∀x:Cube n,
        R.operator x (packetHistoryEmbedding n L hn
          (∑t,(coeff t:ℂ) •matchingRadialPhysicalState n t.val x true))=
          packetHistoryEmbedding n L hn (estimatedChiPacket n bhat coeff x) := by
  obtain ⟨V,hV⟩:=preparationChi_physical n bhat
  let UT:=ctrlUnitary (fun _:Fin (n+1)=>V)
  let U:=ctrlUnitary (fun _:PreparationHistory L=>UT)
  obtain ⟨R,hR,hRr⟩:=canonical_free_word_exists hn U
  refine ⟨R,hR,fun coeff hdom x=>?_⟩
  have he:V (∑t,(coeff t:ℂ) •matchingRadialPhysicalState n t.val x true)=
      estimatedChiPacket n bhat coeff x := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [map_smul]
    by_cases ht:coeff t=0
    · simp [ht]
    · rw [hV t.val x (hdom t ht).1 (hdom t ht).2]
  rw [BitUnitaryWord.operator_apply]
  change R.run x (canonicalWordEmbedding hn (prodState (ket (idealHistory L L))
    (prodState (ket (0:Fin (n+1))) _)))=_
  rw [hRr]
  change canonicalWordEmbedding hn (ctrlUnitary _ (prodState (ket (idealHistory L L)) _))=_
  rw [ctrlUnitary_prodState_ket]
  change canonicalWordEmbedding hn (prodState (ket (idealHistory L L))
    (ctrlUnitary _ (prodState (ket (0:Fin (n+1))) _)))=_
  rw [ctrlUnitary_prodState_ket,he]
  rfl

#print axioms estimated_coin_packet_word
end AiMath.Quantum.Hamming
