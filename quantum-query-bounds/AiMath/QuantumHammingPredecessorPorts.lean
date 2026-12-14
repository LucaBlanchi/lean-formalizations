module

public import AiMath.QuantumHammingMergeMap

@[expose] public section

namespace AiMath.Quantum.Hamming
attribute [local instance] Classical.propDecidable

noncomputable def residualEncode {n : ℕ} (M : Matching n) (i : Fin n) (hi : i∈residual M) :
    Fin (residualCount M) :=Fintype.equivFin (ResidualIndex M) ⟨i,hi⟩

@[simp] theorem residualRoute_encode {n : ℕ} (M : Matching n) (i : Fin n) (hi : i∈residual M) :
    residualRoute M (residualEncode M i hi)=i := by
  exact congrArg Subtype.val ((Fintype.equivFin (ResidualIndex M)).symm_apply_apply ⟨i,hi⟩)

@[simp] theorem residualEncode_route {n : ℕ} (M : Matching n) (i : Fin (residualCount M)) :
    residualEncode M (residualRoute M i) (residualRoute_mem M i)=i := by
  apply residualRoute_injective M
  rw [residualRoute_encode]

 theorem erased_endpoint_residual {n : ℕ} (N : Matching n) (e : Edge n) (he : e∈N.val)
    (i : Fin n) (hi : i∈endpoints e) : i∈residual (eraseEdge N e) := by
  rw [residual,Finset.mem_sdiff]
  exact ⟨Finset.mem_univ _,fun h=>Finset.disjoint_left.mp (erased_edge_disjoint N e he) hi h⟩

noncomputable def predecessorIndexLeft {n : ℕ} (N : Matching n) (e : Edge n) (he : e∈N.val) :=
  residualEncode (eraseEdge N e) e.val.1
    (erased_endpoint_residual N e he _ (by simp [endpoints]))

noncomputable def predecessorIndexRight {n : ℕ} (N : Matching n) (e : Edge n) (he : e∈N.val) :=
  residualEncode (eraseEdge N e) e.val.2
    (erased_endpoint_residual N e he _ (by simp [endpoints]))

 theorem predecessor_indices_ne {n : ℕ} (N : Matching n) (e : Edge n) (he : e∈N.val) :
    predecessorIndexLeft N e he≠predecessorIndexRight N e he := by
  intro h
  have hh:=congrArg (residualRoute (eraseEdge N e)) h
  simp only [predecessorIndexLeft,predecessorIndexRight,residualRoute_encode] at hh
  exact e.property.ne hh

 theorem predecessor_edge {n : ℕ} (N : Matching n) (e : Edge n) (he : e∈N.val) :
    residualPairEdge (eraseEdge N e) (predecessorIndexLeft N e he) (predecessorIndexRight N e he)
      (predecessor_indices_ne N e he)=e := by
  unfold residualPairEdge
  simp only [predecessorIndexLeft,predecessorIndexRight,residualRoute_encode]
  rw [dif_pos e.property]

 theorem predecessor_edge_reverse {n : ℕ} (N : Matching n) (e : Edge n) (he : e∈N.val) :
    residualPairEdge (eraseEdge N e) (predecessorIndexRight N e he) (predecessorIndexLeft N e he)
      (predecessor_indices_ne N e he).symm=e := by
  unfold residualPairEdge
  simp only [predecessorIndexLeft,predecessorIndexRight,residualRoute_encode]
  rw [dif_neg (not_lt_of_ge e.property.le)]

noncomputable def predecessorPort {n : ℕ} (N : Matching n) (e : Edge n) (he : e∈N.val)
    (forward : Bool) : MatchingWalkPort n :=
  some ⟨eraseEdge N e,some (if forward then
    (predecessorIndexLeft N e he,predecessorIndexRight N e he) else
    (predecessorIndexRight N e he,predecessorIndexLeft N e he))⟩

 theorem mergeLabel_predecessorPort {n : ℕ} (N : Matching n) (e : Edge n) (he : e∈N.val)
    (forward : Bool) : mergeLabel n (predecessorPort N e he forward)=some (false,N) := by
  cases forward <;>
    simp only [predecessorPort,Bool.false_eq_true,ite_false,ite_true,mergeLabel,
      dif_neg (predecessor_indices_ne N e he),dif_neg (predecessor_indices_ne N e he).symm]
  all_goals
    congr 2
    apply Subtype.ext
    simp only [residualPairSuccessor,insertEdge_val,eraseEdge_val,
      predecessor_edge,predecessor_edge_reverse]
    exact Finset.insert_erase he

#print axioms mergeLabel_predecessorPort
end AiMath.Quantum.Hamming
