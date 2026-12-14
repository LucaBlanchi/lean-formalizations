module

public import AiMath.QuantumHammingPacketEmbedding
public import AiMath.QuantumHammingRealWalkWord
public import AiMath.QuantumHammingWordFamily
public import AiMath.QuantumHammingWordReindex

@[expose] public section

namespace AiMath.Quantum.Hamming
open Cslib Cslib.Quantum PaperLib.QueryComplexity
attribute [local instance] Classical.propDecidable

 theorem packet_data_reassociate (n L:ℕ) (h:PreparationHistory L) (t:Fin (n+1))
    (v:EuclideanSpace ℂ (MatchingWalkPort n)) :
    wordDataReindex (Equiv.prodAssoc (PreparationHistory L) (Fin (n+1)) (MatchingWalkPort n))
      (prodState (ket (h,t)) v)=prodState (ket h) (prodState (ket t) v) := by
  ext ⟨h',t',p⟩
  change (prodState (ket (h,t)) v).ofLp ((h',t'),p)=_
  by_cases hh:h'=h <;>by_cases ht:t'=t <;>
    simp [prodState_apply,ket_apply,hh,ht,Ne.symm,Prod.mk.injEq]

 theorem packet_walk_encoding (n L:ℕ) (hn:0<n)
    (v:EuclideanSpace ℂ (MatchingWalkPort n)) :
    wordRegisterReindex (Equiv.prodAssoc (PreparationHistory L) (Fin (n+1)) (MatchingWalkPort n))
      (canonicalWordEmbedding hn (prodState (ket (idealHistory L L,(0:Fin (n+1)))) v))=
      packetHistoryEmbedding n L hn v := by
  rw [wordRegisterReindex_canonical,packet_data_reassociate]
  rfl

/-- The suffix runs the genuine T-query walk coherently on the data. The
history and erased target remain inert, even on failure components. Its
correctness is stated for every data vector, without normalization or an
intermediate readout/reset. -/
theorem packetRealWalk_word_exists (n L:ℕ) (hn:0<n) (T:ℕ) :
    ∃R:BitUnitaryWord n (FullPreparationPort n L),R.queries=T ∧
      ∀x v,R.operator x (packetHistoryEmbedding n L hn v)=
        packetHistoryEmbedding n L hn ((matchingRealWalk n x)^[T] v) := by
  obtain ⟨P,hP,hPr⟩:=matchingRealWalk_iterated_word_exists n hn T
  let e:=Equiv.prodAssoc (PreparationHistory L) (Fin (n+1)) (MatchingWalkPort n)
  let Q:=BitUnitaryWord.family (fun _:PreparationHistory L×Fin (n+1)=>P) T
  refine ⟨Q.reindex e,rfl,fun x v=>?_⟩
  rw [BitUnitaryWord.operator_apply,←packet_walk_encoding n L hn v]
  rw [BitUnitaryWord.run_reindex]
  have hQ:=wordFamily_run_canonical hn (fun _:PreparationHistory L×Fin (n+1)=>P) T
    (fun _=>hP) (fun _ x v=>(matchingRealWalk n x)^[T] v)
    (fun _ x v=>hPr x v) x (idealHistory L L,(0:Fin (n+1))) v
  change wordRegisterReindex e (Q.run x (canonicalWordEmbedding hn
    (prodState (ket (idealHistory L L,(0:Fin (n+1)))) v)))=_
  rw [hQ]
  exact packet_walk_encoding n L hn _

#print axioms packet_data_reassociate
#print axioms packetRealWalk_word_exists
end AiMath.Quantum.Hamming
