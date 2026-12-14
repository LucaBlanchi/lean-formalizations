module

public import AiMath.QuantumHammingLayerSupport

@[expose] public section

namespace AiMath.Quantum.Hamming
attribute [local instance] Classical.propDecidable

 theorem radial_up_failure_value (n j : ℕ) (x : Cube n) (M : Matching n) :
    (matchingRadialPhysicalState n j x true).ofLp (some ⟨M,none⟩)=
      (matchingLayerFullState n j x).ofLp M := by
  rw [matchingRadialPhysicalState_up]
  rfl

 theorem radial_up_pair_value (n j : ℕ) (x : Cube n) (M : Matching n)
    (i k : Fin (residualCount M)) :
    (matchingRadialPhysicalState n j x true).ofLp (some ⟨M,some (i,k)⟩)=0 := by
  rw [matchingRadialPhysicalState_up]
  rfl

 theorem radial_up_dummy_value (n j : ℕ) (x : Cube n) :
    (matchingRadialPhysicalState n j x true).ofLp none=0 := by
  rw [matchingRadialPhysicalState_up]
  rfl

 theorem radial_down_failure_value (n j : ℕ) (x : Cube n) (M : Matching n) :
    (matchingRadialPhysicalState n j x false).ofLp (some ⟨M,none⟩)=0 := by
  rw [matchingRadialPhysicalState,matchingMergeIsometry_apply]
  simp [mergeLabel,matchingRadialCoinState,gramFlag_apply]

 theorem radial_down_dummy_value (n j : ℕ) (x : Cube n) :
    (matchingRadialPhysicalState n j x false).ofLp none=
      (matchingLayerFullState n j x).ofLp (emptyMatching n) := by
  rw [matchingRadialPhysicalState,matchingMergeIsometry_apply]
  simp [mergeLabel,mergeCoefficient,matchingRadialCoinState,gramFlag_apply]

 theorem radial_down_succ_dummy_value (n j : ℕ) (x : Cube n) :
    (matchingRadialPhysicalState n (j+1) x false).ofLp none=0 := by
  rw [radial_down_dummy_value,matchingLayerFullState_apply]
  simp [emptyMatching]

 theorem radial_down_pair_diagonal (n j : ℕ) (x : Cube n) (M : Matching n)
    (i : Fin (residualCount M)) :
    (matchingRadialPhysicalState n j x false).ofLp (some ⟨M,some (i,i)⟩)=0 := by
  rw [matchingRadialPhysicalState,matchingMergeIsometry_apply]
  simp [mergeLabel]

 theorem radial_down_pair_value (n j : ℕ) (x : Cube n) (M : Matching n)
    (i k : Fin (residualCount M)) (hik : i≠k) :
    (matchingRadialPhysicalState n j x false).ofLp (some ⟨M,some (i,k)⟩)=
      mergeCoefficient n (some ⟨M,some (i,k)⟩)*
        (matchingLayerFullState n j x).ofLp (residualPairSuccessor M i k hik) := by
  rw [matchingRadialPhysicalState,matchingMergeIsometry_apply]
  simp [mergeLabel,hik,matchingRadialCoinState,gramFlag_apply]

#print axioms radial_down_pair_value
#print axioms radial_up_failure_value
end AiMath.Quantum.Hamming
