module

public import AiMath.QuantumHammingSamplerBlocks
public import AiMath.QuantumHammingMatchingBias
public import AiMath.QuantumHammingRadialState

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
attribute [local instance] Classical.propDecidable

 theorem residualRoute_sign_sum {n : ℕ} (x : Cube n) (M : Matching n) :
    (∑i : Fin (residualCount M),sign x (residualRoute M i))=∑i∈residual M,sign x i := by
  calc
    _ = ∑i : ResidualIndex M,sign x i.val :=
      Fintype.sum_equiv (Fintype.equivFin (ResidualIndex M)).symm _ _ (fun _=>rfl)
    _ = _ := (Finset.sum_subtype (residual M) (fun _=>Iff.rfl) (sign x)).symm

 theorem weighted_routed_bias {n : ℕ} (x : Cube n) (M : Matching n) :
    hWeight x M*(∑i : Fin (residualCount M),sign x (residualRoute M i))=
      (((colorSet x false).card:ℝ)-((colorSet x true).card:ℝ))*hWeight x M := by
  rw [residualRoute_sign_sum,weighted_residual_bias]

 theorem ordered_successor_weight {n : ℕ} (x : Cube n) (M : Matching n)
    (i j : Fin (residualCount M)) (hij : i≠j) :
    (if residualRoute M i<residualRoute M j then (1:ℝ) else -1)*
      hWeight x (residualPairSuccessor M i j hij)=
        hWeight x M*(sign x (residualRoute M i)-sign x (residualRoute M j)) := by
  unfold residualPairSuccessor hWeight
  rw [weight_insertEdge]
  by_cases hlt : residualRoute M i<residualRoute M j <;>
    simp [residualPairEdge,hlt] <;> ring

/-- The up radial state is the actual coherent failure-port state, with no
assumption on the unknown input or on colorful support. -/
theorem matchingRadialPhysicalState_up (n j : ℕ) (x : Cube n) :
    matchingRadialPhysicalState n j x true=
      matchingFailureState n (fun M=>(matchingLayerFullState n j x).ofLp M) := by
  ext p
  rw [matchingRadialPhysicalState,matchingMergeIsometry_apply]
  cases p with
  | none=>simp [mergeLabel,matchingRadialCoinState,gramFlag_apply,matchingFailureState]
  | some p=>
    rcases p with ⟨M,p⟩
    cases p with
    | none=>simp [mergeLabel,mergeCoefficient,matchingRadialCoinState,gramFlag_apply,matchingFailureState]
    | some ij=>
      rcases ij with ⟨i,k⟩
      by_cases h : i=k <;>
        simp [mergeLabel,h,matchingRadialCoinState,gramFlag_apply,matchingFailureState]

#print axioms ordered_successor_weight
#print axioms matchingRadialPhysicalState_up
end AiMath.Quantum.Hamming
