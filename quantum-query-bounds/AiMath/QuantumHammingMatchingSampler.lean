module

public import AiMath.QuantumHammingMatching
public import AiMath.QuantumHammingControlledQuery

@[expose] public section

namespace AiMath.Quantum.Hamming
open Cslib Cslib.Quantum PaperLib.QueryComplexity
attribute [local instance] Classical.propDecidable

abbrev ResidualIndex {n : ℕ} (M : Matching n) := {i : Fin n // i∈residual M}

noncomputable def residualCount {n : ℕ} (M : Matching n) : ℕ :=
  Fintype.card (ResidualIndex M)

/-- The residual-coordinate route is a fixed combinatorial function of M. -/
noncomputable def residualRoute {n : ℕ} (M : Matching n) : Fin (residualCount M)→Fin n :=
  fun i=>((Fintype.equivFin (ResidualIndex M)).symm i).val

abbrev MatchingSamplerPort (n : ℕ) := Sigma (fun M : Matching n=>HammingSamplerPort (residualCount M))

noncomputable def matchingSamplerSignal (n : ℕ) : MatchingSamplerPort n→Option (Fin n) :=
  fun p=>(hammingSamplerSignal (residualCount p.1) p.2).map (residualRoute p.1)

/-- Empty residual sets use the identity gate. Every other block is the
same completed sampler of its known dimension, with coherent M control. -/
noncomputable def residualSamplerUnitary {n : ℕ} (M : Matching n) :
    EuclideanSpace ℂ (HammingSamplerPort (residualCount M))≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (HammingSamplerPort (residualCount M)) := by
  classical
  by_cases h : residualCount M=0
  · exact LinearIsometryEquiv.refl ℂ _
  · letI : NeZero (residualCount M) :=⟨h⟩
    exact hammingSamplerUnitary (residualCount M)

noncomputable def matchingSamplerUnitary (n : ℕ) :
    EuclideanSpace ℂ (MatchingSamplerPort n)≃ₗᵢ[ℂ]EuclideanSpace ℂ (MatchingSamplerPort n) := by
  classical
  exact hammingFamilyUnitary (fun M : Matching n=>HammingSamplerPort (residualCount M))
    residualSamplerUnitary

/-- All matching sizes and all residual routes are implemented coherently
by a single original bit-oracle call and fixed input-independent gates. -/
theorem matchingSampler_one_query (n : ℕ) (hn : 0<n) :
    ∃ V : ValueState (Fin n) (ZMod 2) (MatchingSamplerPort n)≃ₗᵢ[ℂ]
        ValueState (Fin n) (ZMod 2) (MatchingSamplerPort n),
      ∀x : Cube n,∀v : EuclideanSpace ℂ (MatchingSamplerPort n),
        V (modAddOracle 2 x (V.symm (taggedPhaseEmbedding hn (matchingSamplerSignal n) v)))=
          taggedPhaseEmbedding hn (matchingSamplerSignal n)
            (matchingSamplerUnitary n (WithLp.toLp 2 (fun p=>
              (optionPhase (matchingSamplerSignal n p) x:ℂ)*
                ((matchingSamplerUnitary n).symm v).ofLp p))) := by
  classical
  exact hamming_conjugated_phase_one_query n hn (matchingSamplerSignal n) (matchingSamplerUnitary n)

#print axioms matchingSampler_one_query
end AiMath.Quantum.Hamming
