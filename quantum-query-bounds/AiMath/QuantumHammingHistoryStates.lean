module

public import AiMath.QuantumHammingHistorySplit
public import AiMath.QuantumHammingWordReindex

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
open Cslib Cslib.Quantum PaperLib.QueryComplexity
open Papers.arxiv_2608_00741
attribute [local instance] Classical.propDecidable

 theorem wordDataReindex_ket {α β:Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e:α≃β) (a:α) :
    wordDataReindex e (ket a)=ket (e a) := by
  ext b
  change (ket a).ofLp (e.symm b)=(ket (e a)).ofLp b
  simp [ket_apply,e.symm_apply_eq]

/-- The metadata permutation acts coherently on an arbitrary data vector,
not only a classical matching. All labels in the permutation are known. -/
theorem historySplit_prodState {L:ℕ} (k:Fin L) {ι κ:Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι]
    (h:PreparationHistory L) (t:ι) (v:EuclideanSpace ℂ κ) :
    wordDataReindex (historySplitEquiv k ι κ)
      (prodState (ket h) (prodState (ket t) v))=
      prodState (ket (fun i:{i:Fin L//i≠k}=>h i.val))
        (prodState (ket t) (prodState (ket (h k).1) (prodState (ket (h k).2) v))) := by
  calc
    _ = ∑p:κ,v.ofLp p •wordDataReindex (historySplitEquiv k ι κ) (ket (h,(t,p))) := by
      conv_lhs=>rw [←sum_smul_ket v]
      simp only [prodState_sum_right,prodState_smul_right,prodState_ket,map_sum,map_smul]
    _ = ∑p:κ,v.ofLp p •ket ((historySplitEquiv k ι κ) (h,(t,p))) := by
      simp_rw [wordDataReindex_ket]
    _ = _ := by
      conv_rhs=>rw [←sum_smul_ket v]
      simp only [prodState_sum_right,prodState_smul_right,prodState_ket]
      rfl

 theorem historySplit_ideal_state_before {L:ℕ} (k:Fin L) {ι κ:Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι]
    (t:ι) (v:EuclideanSpace ℂ κ) :
    wordDataReindex (historySplitEquiv k ι κ)
      (prodState (ket (idealHistory L k.val)) (prodState (ket t) v))=
      prodState (ket (fun i:{i:Fin L//i≠k}=>idealHistory L k.val i.val))
        (prodState (ket t) (prodState (ket false) (prodState (ket false) v))) := by
  rw [historySplit_prodState,idealHistory_fresh]

 theorem historySplit_ideal_state_after {L:ℕ} (k:Fin L) {ι κ:Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι]
    (t:ι) (v:EuclideanSpace ℂ κ) :
    (wordDataReindex (historySplitEquiv k ι κ)).symm
      (prodState (ket (fun i:{i:Fin L//i≠k}=>idealHistory L k.val i.val))
        (prodState (ket t) (prodState (ket true) (prodState (ket true) v))))=
      prodState (ket (idealHistory L (k.val+1))) (prodState (ket t) v) := by
  apply (wordDataReindex (historySplitEquiv k ι κ)).injective
  rw [LinearIsometryEquiv.apply_symm_apply,historySplit_prodState,idealHistory_passed]
  have he:(fun i:{i:Fin L//i≠k}=>idealHistory L (k.val+1) i.val)=
      (fun i:{i:Fin L//i≠k}=>idealHistory L k.val i.val) :=
    funext (fun i=>idealHistory_other k i.val i.property)
  rw [he]

#print axioms historySplit_prodState
#print axioms historySplit_ideal_state_after
end AiMath.Quantum.Hamming
