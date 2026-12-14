module

public import AiMath.QuantumHammingHistoryPredicate
public import AiMath.QuantumHammingWordFamilyOperator
public import AiMath.QuantumHammingWordReindex
public import AiMath.QuantumHammingProjectionRouting

@[expose] public section

namespace AiMath.Quantum.Hamming
open Cslib Cslib.Quantum PaperLib.QueryComplexity
open Papers.arxiv_2608_00741
attribute [local instance] Classical.propDecidable

abbrev FullPreparationPort (n L:ℕ) := PreparationHistory L×(Fin (n+1)×MatchingWalkPort n)
abbrev LocalPreparationPort (n:ℕ) := Fin (n+1)×(Bool×PreparationPort n)

/-- Extract the fresh pair k, execute the local target-controlled round
while every other history pair is inert, and restore the original ordering.
The single workspace and all its gates are fixed before x is supplied. -/
noncomputable def historyRoundWord (n L:ℕ) (k:Fin L)
    (P:BitUnitaryWord n (LocalPreparationPort n)) :
    BitUnitaryWord n (FullPreparationPort n L) :=
  (BitUnitaryWord.family (fun _:OtherHistory k=>P) P.queries).reindex
    (historySplitEquiv k (Fin (n+1)) (MatchingWalkPort n)).symm

 theorem historyRoundWord_queries (n L:ℕ) (k:Fin L)
    (P:BitUnitaryWord n (LocalPreparationPort n)) :
    (historyRoundWord n L k P).queries=P.queries := rfl

noncomputable def historyRoundRouting (n L:ℕ) (k:Fin L) :
    (Fin n×ZMod 2×FullPreparationPort n L)≃
      OtherHistory k×(Fin n×ZMod 2×LocalPreparationPort n) :=
  (wordRegisterEquiv (historySplitEquiv k (Fin (n+1)) (MatchingWalkPort n))).trans
    (wordFamilyReindex n (OtherHistory k) (LocalPreparationPort n))

 theorem historyRoundRouting_fst (n L:ℕ) (k:Fin L)
    (p:Fin n×ZMod 2×FullPreparationPort n L) :
    ((historyRoundRouting n L k) p).1=
      ((historySplitEquiv k (Fin (n+1)) (MatchingWalkPort n)) p.2.2).1 := by
  rcases p with ⟨a,z,h,t,v⟩
  rfl

 theorem historyRoundWord_operator (n L:ℕ) (k:Fin L)
    (P:BitUnitaryWord n (LocalPreparationPort n)) (x:Cube n) :
    (historyRoundWord n L k P).operator x=
      fiberUnitary (historyRoundRouting n L k) (fun _=>P.operator x) := by
  let e:=historySplitEquiv k (Fin (n+1)) (MatchingWalkPort n)
  let F:=BitUnitaryWord.family (fun _:OtherHistory k=>P) P.queries
  let V:=wordRegisterReindex (n:=n) e.symm
  ext v : 1
  have hr:(historyRoundWord n L k P).operator x v=
      V (F.operator x (V.symm v)) := by
    change (F.reindex e.symm).operator x v=V (F.operator x (V.symm v))
    simp only [BitUnitaryWord.operator_apply]
    have he:=BitUnitaryWord.run_reindex F e.symm x (V.symm v)
    change (F.reindex e.symm).run x (V (V.symm v))=V (F.run x (V.symm v)) at he
    rw [V.apply_symm_apply] at he
    exact he
  rw [hr]
  change V ((BitUnitaryWord.family (fun _:OtherHistory k=>P) P.queries).operator x (V.symm v))=_
  rw [BitUnitaryWord.family_operator _ _ (fun _=>rfl)]
  have hV:V=(wordDataReindex (wordRegisterEquiv (n:=n) e)).symm := by
    dsimp only [V,wordRegisterReindex,wordDataReindex]
    rw [LinearIsometryEquiv.piLpCongrLeft_symm]
    rfl
  rw [hV,LinearIsometryEquiv.symm_symm]
  exact dataReindex_fiberUnitary _ _ _ _

def physicalHistoryPredicate (n L k:ℕ)
    (p:Fin n×ZMod 2×FullPreparationPort n L) : Bool :=historyPass L k p.2.2.1

 theorem physicalHistoryPredicate_before (n L:ℕ) (k:Fin L)
    (p:Fin n×ZMod 2×FullPreparationPort n L) :
    physicalHistoryPredicate n L k.val p=
      otherHistoryPass k ((historyRoundRouting n L k) p).1 := by
  have he:=historyPass_split_before k
    (historySplitEquiv k (Fin (n+1)) (MatchingWalkPort n) p.2.2)
  rw [historyRoundRouting_fst]
  simpa only [Equiv.symm_apply_apply,physicalHistoryPredicate] using he

 theorem physicalHistoryPredicate_next (n L:ℕ) (k:Fin L)
    (p:Fin n×ZMod 2×FullPreparationPort n L)
    (hp:physicalHistoryPredicate n L (k.val+1) p=true) :
    otherHistoryPass k ((historyRoundRouting n L k) p).1=true := by
  have he:=historyPass_split_after k
    (historySplitEquiv k (Fin (n+1)) (MatchingWalkPort n) p.2.2)
  have he':physicalHistoryPredicate n L (k.val+1) p=
      (otherHistoryPass k ((historyRoundRouting n L k) p).1&&
        ((historySplitEquiv k (Fin (n+1)) (MatchingWalkPort n) p.2.2).2.2.1)) := by
    rw [historyRoundRouting_fst]
    simpa only [Equiv.symm_apply_apply,physicalHistoryPredicate] using he
  have hcomp:=he'.symm.trans hp
  cases ho:otherHistoryPass k ((historyRoundRouting n L k) p).1 with
  | false=>simp [ho] at hcomp
  | true=>rfl

/-- The no-reentry premise for coherent accumulation is discharged by the
actual physical round on the whole Hilbert space, with no initialization,
correct-estimate or radial-support assumption. -/
theorem historyRoundWord_no_reentry (n L:ℕ) (k:Fin L)
    (P:BitUnitaryWord n (LocalPreparationPort n)) (x:Cube n)
    (v:ValueState (Fin n) (ZMod 2) (FullPreparationPort n L)) :
    predProj (physicalHistoryPredicate n L (k.val+1)) ((historyRoundWord n L k P).operator x v)=
      predProj (physicalHistoryPredicate n L (k.val+1))
        ((historyRoundWord n L k P).operator x (predProj (physicalHistoryPredicate n L k.val) v)) := by
  rw [historyRoundWord_operator]
  have he:=fiberUnitary_no_reentry (historyRoundRouting n L k) (otherHistoryPass k)
    (physicalHistoryPredicate n L (k.val+1)) (physicalHistoryPredicate_next n L k)
    (fun _=>P.operator x) v
  have hp:(fun q=>otherHistoryPass k ((historyRoundRouting n L k) q).1)=
      physicalHistoryPredicate n L k.val :=
    funext (fun q=>(physicalHistoryPredicate_before n L k q).symm)
  rw [hp] at he
  exact he

#print axioms historyRoundWord_no_reentry
end AiMath.Quantum.Hamming
