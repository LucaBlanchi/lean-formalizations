module

public import AiMath.QuantumHammingMatchingSampler
public import AiMath.QuantumHammingMatchingInsert

@[expose] public section

namespace AiMath.Quantum.Hamming
attribute [local instance] Classical.propDecidable

 theorem residualRoute_mem {n : ℕ} (M : Matching n) (i : Fin (residualCount M)) :
    residualRoute M i∈residual M :=
  ((Fintype.equivFin (ResidualIndex M)).symm i).property

 theorem residualRoute_injective {n : ℕ} (M : Matching n) :
    Function.Injective (residualRoute M) := by
  intro i j h
  apply (Fintype.equivFin (ResidualIndex M)).symm.injective
  exact Subtype.ext h

 theorem residualRoute_surjective {n : ℕ} (M : Matching n) (i : Fin n) (hi : i∈residual M) :
    ∃a : Fin (residualCount M),residualRoute M a=i := by
  refine ⟨Fintype.equivFin (ResidualIndex M) ⟨i,hi⟩,?_⟩
  change ((Fintype.equivFin (ResidualIndex M)).symm
    (Fintype.equivFin (ResidualIndex M) ⟨i,hi⟩)).val=i
  rw [Equiv.symm_apply_apply]

 theorem residualCount_layer {n j : ℕ} (M : Layer n j) :
    residualCount M.val=n-2*j := by
  change Fintype.card {i // i∈residual M.val}=n-2*j
  rw [Fintype.card_coe]
  exact layer_residual_card M

/-- Canonicalize an ordered residual pair. The two orientations will be
merged with opposite signs in the predecessor fiber. -/
noncomputable def residualPairEdge {n : ℕ} (M : Matching n)
    (i j : Fin (residualCount M)) (hij : i≠j) : Edge n := by
  classical
  have hne : residualRoute M i≠residualRoute M j := fun h=>hij (residualRoute_injective M h)
  exact if h : residualRoute M i<residualRoute M j then
    ⟨(residualRoute M i,residualRoute M j),h⟩ else
    ⟨(residualRoute M j,residualRoute M i),lt_of_le_of_ne (le_of_not_gt h) hne.symm⟩

 theorem residualPairEdge_endpoints {n : ℕ} (M : Matching n)
    (i j : Fin (residualCount M)) (hij : i≠j) :
    endpoints (residualPairEdge M i j hij)={residualRoute M i,residualRoute M j} := by
  unfold residualPairEdge
  split_ifs <;> simp [endpoints,Finset.pair_comm]

 theorem residualPairEdge_disjoint {n : ℕ} (M : Matching n)
    (i j : Fin (residualCount M)) (hij : i≠j) :
    Disjoint (endpoints (residualPairEdge M i j hij)) (support M) := by
  rw [residualPairEdge_endpoints,Finset.disjoint_left]
  intro k hk hsupport
  have hi := Finset.mem_sdiff.mp (residualRoute_mem M i)
  have hj := Finset.mem_sdiff.mp (residualRoute_mem M j)
  rcases (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hk : k=residualRoute M i ∨ k=residualRoute M j) with h|h
  · subst k; exact hi.2 hsupport
  · subst k; exact hj.2 hsupport

noncomputable def residualPairSuccessor {n : ℕ} (M : Matching n)
    (i j : Fin (residualCount M)) (hij : i≠j) : Matching n :=
  insertEdge M (residualPairEdge M i j hij) (residualPairEdge_disjoint M i j hij)

 theorem residualPairSuccessor_card {n : ℕ} (M : Matching n)
    (i j : Fin (residualCount M)) (hij : i≠j) :
    (residualPairSuccessor M i j hij).val.card=M.val.card+1 :=
  insertEdge_card M _ _

#print axioms residualPairSuccessor_card
end AiMath.Quantum.Hamming
