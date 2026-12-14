module

public import AiMath.QuantumHammingMatchingRoutes
public import AiMath.QuantumHammingDummyUnitary
public import AiMath.QuantumHammingFiberIsometry

@[expose] public section

namespace AiMath.Quantum.Hamming
attribute [local instance] Classical.propDecidable

noncomputable def emptyMatching (n : ℕ) : Matching n :=⟨∅,by simp⟩

abbrev MatchingCoin (n : ℕ) := Bool×Matching n
abbrev MatchingWalkPort (n : ℕ) := Option (MatchingSamplerPort n)

/-- True is the up/failure coin, false is the down/successor coin. None
ports are junk, never identified with a matching/coin state. -/
noncomputable def mergeLabel (n : ℕ) : MatchingWalkPort n→Option (MatchingCoin n)
  | none=>some (false,emptyMatching n)
  | some ⟨M,none⟩=>some (true,M)
  | some ⟨M,some (i,j)⟩=>if h : i=j then none else
      some (false,residualPairSuccessor M i j h)

/-- The two orientations of a predecessor carry opposite amplitudes. -/
noncomputable def mergeCoefficient (n : ℕ) : MatchingWalkPort n→ℂ
  | none=>1
  | some ⟨_,none⟩=>1
  | some ⟨M,some (i,j)⟩=>if h : i=j then 0 else
      let N :=residualPairSuccessor M i j h
      let c : ℝ :=(Real.sqrt (2*(N.val.card:ℝ)))⁻¹
      if residualRoute M i<residualRoute M j then (c:ℂ) else -(c:ℂ)

noncomputable def walkSignal (n : ℕ) : MatchingWalkPort n→Option (Fin n)
  | none=>none
  | some p=>matchingSamplerSignal n p

noncomputable def walkSamplerUnitary (n : ℕ) :
    EuclideanSpace ℂ (MatchingWalkPort n)≃ₗᵢ[ℂ]EuclideanSpace ℂ (MatchingWalkPort n) :=
  hammingDummyUnitary (matchingSamplerUnitary n)

/-- The physical sampler includes the empty-down dummy and all junk ports.
Only its single labelled phase factor depends on the unknown input. -/
theorem matchingWalkSampler_one_query (n : ℕ) (hn : 0<n) :
    ∃ V : Cslib.Quantum.ValueState (Fin n) (ZMod 2) (MatchingWalkPort n)≃ₗᵢ[ℂ]
        Cslib.Quantum.ValueState (Fin n) (ZMod 2) (MatchingWalkPort n),
      ∀x : Cube n,∀v : EuclideanSpace ℂ (MatchingWalkPort n),
        V (PaperLib.QueryComplexity.modAddOracle 2 x
          (V.symm (taggedPhaseEmbedding hn (walkSignal n) v)))=
          taggedPhaseEmbedding hn (walkSignal n)
            (walkSamplerUnitary n (WithLp.toLp 2 (fun p=>
              (optionPhase (walkSignal n p) x:ℂ)*((walkSamplerUnitary n).symm v).ofLp p))) := by
  exact hamming_conjugated_phase_one_query n hn (walkSignal n) (walkSamplerUnitary n)

/- Fiber normalization, not merely a unitary completion, is the remaining
combinatorial obligation before mergeLabel can define the matching/coin
embedding. No normalization theorem is assumed here. -/
#print axioms matchingWalkSampler_one_query
end AiMath.Quantum.Hamming
