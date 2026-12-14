module

public import AiMath.QuantumHammingHistorySplit

@[expose] public section

namespace AiMath.Quantum.Hamming
attribute [local instance] Classical.propDecidable

def historyPass (L k:ℕ) (h:PreparationHistory L) : Bool :=
  decide (∀i:Fin L,i.val<k→(h i).1=true)

def otherHistoryPass {L:ℕ} (k:Fin L) (h:OtherHistory k) : Bool :=
  decide (∀i:{i:Fin L//i≠k},i.val.val<k.val→(h i).1=true)

 theorem historyPass_ideal (L k:ℕ) : historyPass L k (idealHistory L k)=true := by
  change decide (∀i:Fin L,i.val<k→(idealHistory L k i).1=true)=true
  apply decide_eq_true
  intro i hi
  simp [idealHistory,hi]

 theorem historyPass_split_before {L:ℕ} (k:Fin L) {ι κ:Type*}
    (q:OtherHistory k×(ι×(Bool×(Bool×κ)))) :
    historyPass L k.val ((historySplitEquiv k ι κ).symm q).1=
      otherHistoryPass k q.1 := by
  apply Bool.decide_congr
  constructor
  · intro h i hi
    have he:=h i.val hi
    simpa [historySplitEquiv,i.property] using he
  · intro h i hi
    have hne:i≠k :=by intro he;subst i;omega
    have he:=h ⟨i,hne⟩ hi
    simpa [historySplitEquiv,hne] using he

 theorem historyPass_split_after {L:ℕ} (k:Fin L) {ι κ:Type*}
    (q:OtherHistory k×(ι×(Bool×(Bool×κ)))) :
    historyPass L (k.val+1) ((historySplitEquiv k ι κ).symm q).1=
      (otherHistoryPass k q.1&&q.2.2.1) := by
  rw [Bool.eq_iff_iff]
  simp only [historyPass,otherHistoryPass,decide_eq_true_eq,Bool.and_eq_true]
  constructor
  · intro h
    constructor
    · intro i hi
      have he:=h i.val (by omega)
      simpa [historySplitEquiv,i.property] using he
    · have he:=h k (by omega)
      simpa [historySplitEquiv] using he
  · rintro ⟨h,hflag⟩ i hi
    by_cases hne:i=k
    · subst i
      simpa [historySplitEquiv] using hflag
    · have hval:i.val≠k.val:=fun h=>hne (Fin.ext h)
      have he:=h ⟨i,hne⟩ (show i.val<k.val by omega)
      simpa [historySplitEquiv,hne] using he

#print axioms historyPass_split_after
end AiMath.Quantum.Hamming
