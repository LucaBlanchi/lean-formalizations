module

public import AiMath.QuantumHammingPreparationSampler

@[expose] public section

set_option maxRecDepth 2000
namespace AiMath.Quantum.Hamming
open Cslib Cslib.Quantum PaperLib.QueryComplexity
open Papers.arxiv_2608_00741
attribute [local instance] Classical.propDecidable

noncomputable def preparationAncilla (n : ℕ) (a b : ℝ) (h:a^2+b^2=1) :
    EuclideanSpace ℂ (PreparationPort n)≃ₗᵢ[ℂ]EuclideanSpace ℂ (PreparationPort n) :=
  tensorUnitary (ancillaPreparation a b h) (LinearIsometryEquiv.refl ℂ _)

noncomputable def preparationA (n : ℕ) (a b : ℝ) (h:a^2+b^2=1) (x:Cube n) :
    EuclideanSpace ℂ (PreparationPort n)≃ₗᵢ[ℂ]EuclideanSpace ℂ (PreparationPort n) :=
  (preparationSampler n x).trans (preparationAncilla n a b h)

noncomputable def preparationGrover (n : ℕ) (a b : ℝ) (h:a^2+b^2=1) (x:Cube n) :
    EuclideanSpace ℂ (PreparationPort n)≃ₗᵢ[ℂ]EuclideanSpace ℂ (PreparationPort n) :=
  (preparationSuccessReflection n).trans ((preparationA n a b h x).symm.trans
    ((preparationInputReflection n).trans ((preparationA n a b h x).trans
      (knownPredicatePhase (fun _=>true)))))

 theorem preparationSampler_symm (n:ℕ) (x:Cube n) :
    (preparationSampler n x).symm=preparationSampler n x := by
  have hK:(matchingSamplerOperator n x).symm=matchingSamplerOperator n x := by
    ext v : 1
    apply (matchingSamplerOperator n x).injective
    rw [LinearIsometryEquiv.apply_symm_apply,matchingSamplerOperator_apply,
      matchingSamplerOperator_apply,matchingPhysicalSampler_involutive]
  ext v p
  change ((matchingSamplerOperator n x).symm (condState p.1 v)).ofLp p.2=
    (matchingSamplerOperator n x (condState p.1 v)).ofLp p.2
  rw [hK]

 theorem preparationA_words_exist (n:ℕ) (hn:0<n) (a b:ℝ) (h:a^2+b^2=1) :
    ∃P Q:BitUnitaryWord n (PreparationPort n),P.queries=1 ∧Q.queries=1 ∧
      (∀x v,P.run x (canonicalWordEmbedding hn v)=canonicalWordEmbedding hn (preparationA n a b h x v)) ∧
      (∀x v,Q.run x (canonicalWordEmbedding hn v)=canonicalWordEmbedding hn ((preparationA n a b h x).symm v)) := by
  obtain ⟨K,hK,hKr⟩:=preparationSampler_word_exists n hn
  obtain ⟨R,hR,hRr⟩:=canonical_free_word_exists hn (preparationAncilla n a b h)
  obtain ⟨S,hS,hSr⟩:=canonical_free_word_exists hn (preparationAncilla n a b h).symm
  refine ⟨K.andThen R,S.andThen K,?_,?_,?_,?_⟩
  · change K.queries+R.queries=1;omega
  · change S.queries+K.queries=1;omega
  · intro x v
    rw [BitUnitaryWord.run_andThen,hKr,hRr]
    rfl
  · intro x v
    rw [BitUnitaryWord.run_andThen,hSr,hKr]
    change canonicalWordEmbedding hn (preparationSampler n x ((preparationAncilla n a b h).symm v))=
      canonicalWordEmbedding hn ((preparationSampler n x).symm ((preparationAncilla n a b h).symm v))
    rw [preparationSampler_symm]


/-- The two reflections inspect known matching/ancilla labels, not the
unknown radial state. The global minus is included as a real free gate. -/
theorem preparationGrover_word_exists (n:ℕ) (hn:0<n) (a b:ℝ) (h:a^2+b^2=1) :
    ∃P:BitUnitaryWord n (PreparationPort n),P.queries=2 ∧
      ∀x v,P.run x (canonicalWordEmbedding hn v)=canonicalWordEmbedding hn (preparationGrover n a b h x v) := by
  obtain ⟨A,B,hA,hB,hAr,hBr⟩:=preparationA_words_exist n hn a b h
  obtain ⟨R,hR,hRr⟩:=canonical_free_word_exists hn (preparationSuccessReflection n)
  obtain ⟨S,hS,hSr⟩:=canonical_free_word_exists hn (preparationInputReflection n)
  obtain ⟨T,hT,hTr⟩:=canonical_free_word_exists hn (knownPredicatePhase (fun _:PreparationPort n=>true))
  refine ⟨((((R.andThen B).andThen S).andThen A).andThen T),?_,fun x v=>?_⟩
  · change R.queries+B.queries+S.queries+A.queries+T.queries=2;omega
  · rw [BitUnitaryWord.run_andThen,BitUnitaryWord.run_andThen,BitUnitaryWord.run_andThen,
      BitUnitaryWord.run_andThen,hRr,hBr,hSr,hAr,hTr]
    rfl

/-- All branches use the same odd finite query cap, even if the estimated
bias was inaccurate. This is a genuine coherent program on arbitrary states. -/
theorem preparationAmplified_word_exists (n:ℕ) (hn:0<n) (a b:ℝ) (h:a^2+b^2=1) (m:ℕ) :
    ∃P:BitUnitaryWord n (PreparationPort n),P.queries=2*m+1 ∧
      ∀x v,P.run x (canonicalWordEmbedding hn v)=canonicalWordEmbedding hn
        ((preparationGrover n a b h x)^[m] (preparationA n a b h x v)) := by
  obtain ⟨A,B,hA,hB,hAr,hBr⟩:=preparationA_words_exist n hn a b h
  obtain ⟨G,hG,hGr⟩:=preparationGrover_word_exists n hn a b h
  refine ⟨A.andThen (G.iterateWord m),?_,fun x v=>?_⟩
  · change A.queries+(G.iterateWord m).queries=2*m+1
    rw [BitUnitaryWord.repeat_queries,hA,hG];omega
  · rw [BitUnitaryWord.run_andThen,hAr,BitUnitaryWord.run_repeat]
    induction m with
    | zero=>rfl
    | succ k ih=>rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,hGr]

#print axioms preparationA_words_exist
#print axioms preparationAmplified_word_exists
end AiMath.Quantum.Hamming
