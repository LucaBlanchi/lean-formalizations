module

public import AiMath.QuantumHammingPreparationRadial
public import AiMath.QuantumHammingCanonicalWord
public import AiMath.QuantumHammingRadialReflection

@[expose] public section

namespace AiMath.Quantum.Hamming
open Cslib Cslib.Quantum PaperLib.QueryComplexity
open Papers.arxiv_2608_00741
attribute [local instance] Classical.propDecidable

noncomputable def matchingSamplerOperator (n : ℕ) (x : Cube n) :
    EuclideanSpace ℂ (MatchingWalkPort n)≃ₗᵢ[ℂ]EuclideanSpace ℂ (MatchingWalkPort n) :=
  (walkSamplerUnitary n).symm.trans
    ((knownPredicatePhase (fun p=>match walkSignal n p with
      | none=>false | some i=>x i)).trans (walkSamplerUnitary n))

 theorem matchingSamplerOperator_apply (n : ℕ) (x : Cube n)
    (v : EuclideanSpace ℂ (MatchingWalkPort n)) :
    matchingSamplerOperator n x v=matchingPhysicalSampler n x v := by
  change walkSamplerUnitary n (knownPredicatePhase _ ((walkSamplerUnitary n).symm v))=_
  unfold matchingPhysicalSampler
  congr 1
  ext p
  rw [knownPredicatePhase_apply]
  change (if (match walkSignal n p with | none=>false | some i=>x i) then
    -((walkSamplerUnitary n).symm v).ofLp p else ((walkSamplerUnitary n).symm v).ofLp p)=_
  cases hs:walkSignal n p with
  | none=>simp [hs,optionPhase]
  | some i=>cases hx:x i <;>simp [hs,hx,optionPhase,bitSign]

noncomputable def preparationSampler (n : ℕ) (x : Cube n) :
    EuclideanSpace ℂ (PreparationPort n)≃ₗᵢ[ℂ]EuclideanSpace ℂ (PreparationPort n) :=
  ctrlUnitary (fun _ : Bool=>matchingSamplerOperator n x)

 theorem preparationSampler_product (n : ℕ) (x : Cube n) (anc : Bool)
    (v : EuclideanSpace ℂ (MatchingWalkPort n)) :
    preparationSampler n x (prodState (ket anc) v)=
      prodState (ket anc) (matchingPhysicalSampler n x v) := by
  rw [preparationSampler,ctrlUnitary_prodState_ket,matchingSamplerOperator_apply]

/-- The extra preparation ancilla does not increase the query count.
The implementing program is fixed independently of x and works on every
state of the full port space, including failed preparation branches. -/
theorem preparationSampler_word_exists (n : ℕ) (hn : 0<n) :
    ∃P:BitUnitaryWord n (PreparationPort n),P.queries=1 ∧
      ∀x v,P.run x (canonicalWordEmbedding hn v)=
        canonicalWordEmbedding hn (preparationSampler n x v) := by
  let U:=ctrlUnitary (fun _ : Bool=>walkSamplerUnitary n)
  obtain ⟨P,hP,hPr⟩:=canonical_conjugated_word_exists hn
    (fun p:PreparationPort n=>walkSignal n p.2) U
  refine ⟨P,hP,fun x v=>?_⟩
  rw [hPr]
  congr 1
  ext p
  change (walkSamplerUnitary n
    (condState p.1 (WithLp.toLp 2 (fun s:PreparationPort n=>
      (optionPhase (walkSignal n s.2) x:ℂ)*(U.symm v).ofLp s)))).ofLp p.2=
    (matchingSamplerOperator n x (condState p.1 v)).ofLp p.2
  rw [matchingSamplerOperator_apply]
  unfold matchingPhysicalSampler
  apply congrArg (fun w : EuclideanSpace ℂ (MatchingWalkPort n)=>(walkSamplerUnitary n w).ofLp p.2)
  ext q
  rfl

 theorem preparationSampler_radial_up (n j : ℕ) (x : Cube n) (anc : Bool)
    (hj : j < min (colorSet x false).card (colorSet x true).card) :
    preparationSampler n x (preparationRadialState n j x anc true)=
      (radialMu n j x:ℂ) •preparationRadialState n j x anc true+
      (radialBeta n j x:ℂ) •preparationRadialState n (j+1) x anc false := by
  rw [preparationRadialState,preparationSampler_product,matchingPhysicalSampler_radial_forward n j x hj,
    prodState_add_right,prodState_smul_right,prodState_smul_right]
  rfl

 theorem preparationSampler_radial_down (n j : ℕ) (x : Cube n) (anc : Bool)
    (hj : j < min (colorSet x false).card (colorSet x true).card) :
    preparationSampler n x (preparationRadialState n (j+1) x anc false)=
      (radialBeta n j x:ℂ) •preparationRadialState n j x anc true-
      (radialMu n j x:ℂ) •preparationRadialState n (j+1) x anc false := by
  rw [preparationRadialState,preparationSampler_product,matchingPhysicalSampler_radial_backward n j x hj]
  ext p
  simp only [preparationRadialState,prodState_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  ring

#print axioms preparationSampler_word_exists
#print axioms preparationSampler_radial_down
end AiMath.Quantum.Hamming
