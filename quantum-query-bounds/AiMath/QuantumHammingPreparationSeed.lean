module

public import AiMath.QuantumHammingPreparationRadial
public import AiMath.QuantumHammingRadialOrthonormal

@[expose] public section

namespace AiMath.Quantum.Hamming
open Cslib Cslib.Quantum PaperLib.QueryComplexity
attribute [local instance] Classical.propDecidable

 theorem matchingLayerFullState_zero (n:ℕ) (x:Cube n) :
    matchingLayerFullState n 0 x=ket (emptyMatching n) := by
  ext M
  rw [matchingLayerFullState_apply]
  by_cases hM:M.val.card=0
  · have he:M=emptyMatching n := by
      apply Subtype.ext
      exact Finset.card_eq_zero.mp hM
    subst M
    simp [emptyMatching,hWeight,weight,Lambda_zero,ket_apply]
  · have he:M≠emptyMatching n := by
      intro he
      apply hM
      simp [he,emptyMatching]
    simp [hM,he,ket_apply]

/-- The physical seed is fixed before the input is supplied. -/
noncomputable def matchingPreparationSeed (n:ℕ) :
    EuclideanSpace ℂ (MatchingWalkPort n) :=
  matchingRadialPhysicalState n 0 (fun _=>false) true

 theorem matchingPreparationSeed_eq (n:ℕ) (x:Cube n) :
    matchingPreparationSeed n=matchingRadialPhysicalState n 0 x true := by
  unfold matchingPreparationSeed
  rw [matchingRadialPhysicalState_up,matchingRadialPhysicalState_up,
    matchingLayerFullState_zero,matchingLayerFullState_zero]

#print axioms matchingPreparationSeed_eq
end AiMath.Quantum.Hamming
