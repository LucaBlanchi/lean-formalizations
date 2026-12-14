module

public import AiMath.QuantumHammingPreparationFlags

@[expose] public section

namespace AiMath.Quantum.Hamming
attribute [local instance] Classical.propDecidable

abbrev PreparationHistory (L:ℕ) := Fin L→Bool×Bool
abbrev OtherHistory {L:ℕ} (k:Fin L) := {i:Fin L//i≠k}→Bool×Bool

/-- A known permutation brings one fresh (flag,ancilla) pair next to the
data register while keeping every other history pair as an inert control. -/
def historySplitEquiv {L:ℕ} (k:Fin L) (ι κ:Type*) :
    PreparationHistory L×(ι×κ)≃OtherHistory k×(ι×(Bool×(Bool×κ))) where
  toFun p:=((fun i=>p.1 i.val),(p.2.1,(p.1 k).1,((p.1 k).2,p.2.2)))
  invFun p:=((fun i=>if hi:i=k then (p.2.2.1,p.2.2.2.1) else p.1 ⟨i,hi⟩),(p.2.1,p.2.2.2.2))
  left_inv p:=by
    rcases p with ⟨h,t,v⟩
    apply Prod.ext
    · funext i
      by_cases hi:i=k <;>simp [hi]
    · rfl
  right_inv p:=by
    rcases p with ⟨h,t,f,a,v⟩
    apply Prod.ext
    · funext i
      simp [i.property]
    · simp

/-- Pairs before k have passed and retain local ancilla value one; all
future pairs are fresh zero. This pattern is independent of the target. -/
def idealHistory (L k:ℕ) : PreparationHistory L :=
  fun i=>if i.val<k then (true,true) else (false,false)

 theorem idealHistory_fresh {L:ℕ} (k:Fin L) :
    idealHistory L k.val k=(false,false) := by simp [idealHistory]

 theorem idealHistory_passed {L:ℕ} (k:Fin L) :
    idealHistory L (k.val+1) k=(true,true) := by simp [idealHistory]

 theorem idealHistory_other {L:ℕ} (k i:Fin L) (hi:i≠k) :
    idealHistory L (k.val+1) i=idealHistory L k.val i := by
  have hne:i.val≠k.val:=fun h=>hi (Fin.ext h)
  have he:i.val<k.val+1 ↔i.val<k.val:=by omega
  simp [idealHistory,he]

 theorem historySplit_ideal_before {L:ℕ} (k:Fin L) {ι κ:Type*} (t:ι) (v:κ) :
    historySplitEquiv k ι κ (idealHistory L k.val,(t,v))=
      ((fun i=>idealHistory L k.val i.val),(t,(false,(false,v)))) := by
  simp [historySplitEquiv,idealHistory]

 theorem historySplit_ideal_after {L:ℕ} (k:Fin L) {ι κ:Type*} (t:ι) (v:κ) :
    (historySplitEquiv k ι κ).symm
      ((fun i=>idealHistory L k.val i.val),(t,(true,(true,v))))=
      (idealHistory L (k.val+1),(t,v)) := by
  apply Prod.ext
  · funext i
    by_cases hi:i=k
    · subst i
      simp [historySplitEquiv,idealHistory]
    · simp only [historySplitEquiv,Equiv.coe_fn_symm_mk,dif_neg hi]
      exact (idealHistory_other k i hi).symm
  · rfl

#print axioms historySplit_ideal_after
end AiMath.Quantum.Hamming
