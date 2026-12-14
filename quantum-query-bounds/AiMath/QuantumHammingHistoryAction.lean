module

public import AiMath.QuantumHammingHistoryRound
public import AiMath.QuantumHammingPreparationProjection

@[expose] public section

namespace AiMath.Quantum.Hamming
open Cslib Cslib.Quantum PaperLib.QueryComplexity
open Papers.arxiv_2608_00741
attribute [local instance] Classical.propDecidable

 theorem otherHistoryPass_ideal {L:ℕ} (k:Fin L) :
    otherHistoryPass k (fun i=>idealHistory L k.val i.val)=true := by
  apply decide_eq_true
  intro i hi
  simp [idealHistory,hi]

/-- The enlarged all-pass projector on an actual reindexed physical state
is exactly the fresh-flag slice. Ancillas and failure histories are retained. -/
theorem history_projected_state (n L:ℕ) (hn:0<n) (k:Fin L) (t:Fin (n+1))
    (z:EuclideanSpace ℂ (Bool×PreparationPort n)) :
    let e:=historySplitEquiv k (Fin (n+1)) (MatchingWalkPort n)
    let H:OtherHistory k:=fun i=>idealHistory L k.val i.val
    let V:=wordRegisterReindex (n:=n) e.symm
    predProj (physicalHistoryPredicate n L (k.val+1))
      (V (canonicalWordEmbedding hn (prodState (ket H) (prodState (ket t) z))))=
      V (canonicalWordEmbedding hn (prodState (ket H)
        (prodState (ket t) (prodState (ket true) (condState true z))))) := by
  dsimp only
  let e:=historySplitEquiv k (Fin (n+1)) (MatchingWalkPort n)
  let H:OtherHistory k:=fun i=>idealHistory L k.val i.val
  let eV:=wordRegisterEquiv (n:=n) e.symm
  let p:=physicalHistoryPredicate n L (k.val+1)
  let pL:(OtherHistory k×LocalPreparationPort n) → Bool:=
    fun q=>otherHistoryPass k q.1&&q.2.2.1
  have hmask:(fun q=>p (eV q))=(fun q:Fin n×ZMod 2×(OtherHistory k×LocalPreparationPort n)=>pL q.2.2) := by
    funext q
    rcases q with ⟨i,a,h,t,f,b,v⟩
    exact historyPass_split_after k (h,(t,(f,(b,v))))
  let w:=canonicalWordEmbedding hn (prodState (ket H) (prodState (ket t) z))
  have he:=dataReindex_predProj eV (fun q=>p (eV q)) w
  simp only [Equiv.apply_symm_apply] at he
  rw [hmask] at he
  change predProj p (wordDataReindex eV w)=_
  rw [←he,canonical_predProj]
  change wordDataReindex eV (canonicalWordEmbedding hn
    (predProj pL (prodState (ket H) (prodState (ket t) z))))=_
  rw [show pL=(fun q:OtherHistory k×LocalPreparationPort n=>otherHistoryPass k q.1&&q.2.2.1) from rfl]
  rw [predProj_known_control (otherHistoryPass k) (fun q:LocalPreparationPort n=>q.2.1)
    H (otherHistoryPass_ideal k) (prodState (ket t) z)]
  rw [predProj_snd_product (fun q:Bool×PreparationPort n=>q.1) t z,predProj_flag_slice]
  have hV:wordDataReindex eV=(wordRegisterReindex (n:=n) e).symm := by
    dsimp only [eV,wordDataReindex,wordRegisterReindex]
    rw [LinearIsometryEquiv.piLpCongrLeft_symm]
    rfl
  rw [hV]
  ext q
  simp only [wordRegisterReindex,LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply]
  simp [e,H,canonicalWordEmbedding,taggedPhaseEmbedding_apply,prodState_apply,ket_apply]
  rcases q with ⟨index,answer,h,target,port⟩
  rfl

/-- Concrete one-round ideal-state action of a physical query word. The
only local premises are an actual execution equality and its verified fresh
flag slice; the full history register and its projector are implemented here. -/
theorem historyRoundWord_action (n L:ℕ) (hn:0<n) (k:Fin L)
    (P:BitUnitaryWord n (LocalPreparationPort n)) (x:Cube n) (t:Fin (n+1))
    (v w:EuclideanSpace ℂ (MatchingWalkPort n))
    (z:EuclideanSpace ℂ (Bool×PreparationPort n)) (amp:ℂ)
    (hr:P.run x (canonicalWordEmbedding hn
      (prodState (ket t) (prodState (ket false) (prodState (ket false) v))))=
      canonicalWordEmbedding hn (prodState (ket t) z))
    (hz:condState true z=amp •prodState (ket true) w) :
    predProj (physicalHistoryPredicate n L (k.val+1))
      ((historyRoundWord n L k P).run x (canonicalWordEmbedding hn
        (prodState (ket (idealHistory L k.val)) (prodState (ket t) v))))=
      amp •canonicalWordEmbedding hn
        (prodState (ket (idealHistory L (k.val+1))) (prodState (ket t) w)) := by
  let e:=historySplitEquiv k (Fin (n+1)) (MatchingWalkPort n)
  let H:OtherHistory k:=fun i=>idealHistory L k.val i.val
  let F:=BitUnitaryWord.family (fun _:OtherHistory k=>P) P.queries
  let V:=wordRegisterReindex (n:=n) e.symm
  have hV:V.symm=wordRegisterReindex (n:=n) e := by
    dsimp only [V,wordRegisterReindex]
    rw [LinearIsometryEquiv.piLpCongrLeft_symm]
    rfl
  have hi:canonicalWordEmbedding hn
      (prodState (ket (idealHistory L k.val)) (prodState (ket t) v))=
      V (canonicalWordEmbedding hn (prodState (ket H)
        (prodState (ket t) (prodState (ket false) (prodState (ket false) v))))) := by
    apply V.symm.injective
    rw [V.symm_apply_apply,hV,wordRegisterReindex_canonical,historySplit_ideal_state_before]
  have hRun:(historyRoundWord n L k P).run x (canonicalWordEmbedding hn
      (prodState (ket (idealHistory L k.val)) (prodState (ket t) v)))=
      V (canonicalWordEmbedding hn (prodState (ket H) (prodState (ket t) z))) := by
    rw [hi]
    change (F.reindex e.symm).run x (V _) =_
    rw [BitUnitaryWord.run_reindex]
    rw [←wordFamily_canonicalEncoding hn H _,BitUnitaryWord.run_family _ _ (fun _=>rfl),hr,
      wordFamily_canonicalEncoding]
  rw [hRun,history_projected_state n L hn k t z,hz]
  simp only [prodState_smul_right,map_smul]
  congr 1
  rw [wordRegisterReindex_canonical]
  change canonicalWordEmbedding hn (wordDataReindex e.symm _)=_
  rw [show wordDataReindex e.symm=(wordDataReindex e).symm from
    (LinearIsometryEquiv.piLpCongrLeft_symm e).symm]
  rw [historySplit_ideal_state_after]

#print axioms history_projected_state
#print axioms historyRoundWord_action
end AiMath.Quantum.Hamming
