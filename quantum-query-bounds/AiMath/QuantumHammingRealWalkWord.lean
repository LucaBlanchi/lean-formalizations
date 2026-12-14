module

public import AiMath.QuantumHammingRealWalk
public import AiMath.QuantumHammingCanonicalWord

@[expose] public section

namespace AiMath.Quantum.Hamming
open Cslib Cslib.Quantum PaperLib.QueryComplexity
attribute [local instance] Classical.propDecidable

/-- The real-stencil walk is an actual one-query coherent word in the fixed
canonical encoding. The known gates are Z, the sampler conjugation, then S.
The assertion is on every data vector, not just a successful radial packet. -/
theorem matchingRealWalk_word_exists (n : ℕ) (hn : 0<n) :
    ∃P:BitUnitaryWord n (MatchingWalkPort n),P.queries=1 ∧
      ∀x v,P.run x (canonicalWordEmbedding hn v)=
        canonicalWordEmbedding hn (matchingRealWalk n x v) := by
  obtain ⟨Z,hZ,hZr⟩:=canonical_free_word_exists hn (matchingFreeCoinPhase n)
  obtain ⟨K,hK,hKr⟩:=canonical_conjugated_word_exists hn
    (walkSignal n) (walkSamplerUnitary n)
  obtain ⟨S,hS,hSr⟩:=canonical_free_word_exists hn (matchingFreeCoin n)
  refine ⟨(Z.andThen K).andThen S,?_,fun x v=>?_⟩
  · change Z.queries+K.queries+S.queries=1
    omega
  · rw [BitUnitaryWord.run_andThen,BitUnitaryWord.run_andThen,hZr,hKr,hSr]
    rfl

/-- Repeating the actual coherent word costs exactly T standard bit queries.
There is no intermediate measurement, fresh preparation, or replacement of
its state by a distribution. -/
theorem matchingRealWalk_iterated_word_exists (n : ℕ) (hn : 0<n) (T : ℕ) :
    ∃P:BitUnitaryWord n (MatchingWalkPort n),P.queries=T ∧
      ∀x v,P.run x (canonicalWordEmbedding hn v)=
        canonicalWordEmbedding hn ((matchingRealWalk n x)^[T] v) := by
  obtain ⟨P,hP,hPr⟩:=matchingRealWalk_word_exists n hn
  refine ⟨P.iterateWord T,?_,fun x v=>?_⟩
  · rw [BitUnitaryWord.repeat_queries,hP,Nat.mul_one]
  · rw [BitUnitaryWord.run_repeat]
    induction T with
    | zero=>rfl
    | succ T ih=>
      rw [Function.iterate_succ_apply',ih,hPr,Function.iterate_succ_apply']

#print axioms matchingRealWalk_word_exists
#print axioms matchingRealWalk_iterated_word_exists
end AiMath.Quantum.Hamming
