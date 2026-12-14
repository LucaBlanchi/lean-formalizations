module

public import AiMath.QuantumHammingMergeIsometry

@[expose] public section

namespace AiMath.Quantum.Hamming
open Cslib Cslib.Quantum PaperLib.QueryComplexity
attribute [local instance] Classical.propDecidable

noncomputable def matchingFreeCoin (n : ℕ) :
    EuclideanSpace ℂ (MatchingWalkPort n)≃ₗᵢ[ℂ]EuclideanSpace ℂ (MatchingWalkPort n) :=
  Classical.choose (matchingMerge_coinFlip_unitary_exists n)

 theorem matchingFreeCoin_embedded (n : ℕ) (v : EuclideanSpace ℂ (MatchingCoin n)) :
    matchingFreeCoin n (matchingMergeIsometry n v)=
      matchingMergeIsometry n (matchingCoinFlip n v) :=
  Classical.choose_spec (matchingMerge_coinFlip_unitary_exists n) v

noncomputable def matchingPhysicalSampler (n : ℕ) (x : Cube n)
    (v : EuclideanSpace ℂ (MatchingWalkPort n)) : EuclideanSpace ℂ (MatchingWalkPort n) :=
  walkSamplerUnitary n (WithLp.toLp 2 (fun p=>
    (optionPhase (walkSignal n p) x:ℂ)*((walkSamplerUnitary n).symm v).ofLp p))

noncomputable def matchingPhysicalWalk (n : ℕ) (x : Cube n)
    (v : EuclideanSpace ℂ (MatchingWalkPort n)) : EuclideanSpace ℂ (MatchingWalkPort n) :=
  matchingFreeCoin n (matchingPhysicalSampler n x v)

/-- The full, corrected walk on the actual finite port space (including
empty-down and junk) is implemented by two fixed gates around one original
binary-oracle call. No global predecessor-subspace invariance is assumed. -/
theorem matchingPhysicalWalk_one_query (n : ℕ) (hn : 0<n) :
    ∃ U₀ U₁ : ValueState (Fin n) (ZMod 2) (MatchingWalkPort n)≃ₗᵢ[ℂ]
        ValueState (Fin n) (ZMod 2) (MatchingWalkPort n),
      ∀x : Cube n,∀v : EuclideanSpace ℂ (MatchingWalkPort n),
        U₁ (modAddOracle 2 x (U₀ (taggedPhaseEmbedding hn (walkSignal n) v)))=
          taggedPhaseEmbedding hn (walkSignal n) (matchingPhysicalWalk n x v) := by
  let E :=taggedPhaseEmbedding hn (walkSignal n)
  obtain ⟨V,hV⟩:=matchingWalkSampler_one_query n hn
  obtain ⟨T,hT⟩:=hamming_unitary_lift_isometry E (matchingFreeCoin n)
  refine ⟨V.symm,V.trans T,fun x v=>?_⟩
  change T (V (modAddOracle 2 x (V.symm (E v))))=E (matchingPhysicalWalk n x v)
  rw [hV]
  exact hT _

#print axioms matchingPhysicalWalk_one_query
end AiMath.Quantum.Hamming
