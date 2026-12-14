module

public import AiMath.QuantumHammingRadialReflection

@[expose] public section

namespace AiMath.Quantum.Hamming
attribute [local instance] Classical.propDecidable

 theorem matchingFreeCoin_radialState (n j : ℕ) (x : Cube n) (coin : Bool) :
    matchingFreeCoin n (matchingRadialPhysicalState n j x coin)=
      matchingRadialPhysicalState n j x (!coin) := by
  simp only [matchingRadialPhysicalState]
  rw [matchingFreeCoin_embedded]
  congr 1
  ext p
  rcases p with ⟨b,M⟩
  change (matchingRadialCoinState n j x coin).ofLp (!b,M)=
    (matchingRadialCoinState n j x (!coin)).ofLp (b,M)
  simp only [matchingRadialCoinState,gramFlag_apply]
  cases coin <;> cases b <;> rfl

/-- Actual physical walk columns before the known carrier conjugation. -/
theorem matchingPhysicalWalk_radial_up (n j : ℕ) (x : Cube n)
    (hj : j<min (colorSet x false).card (colorSet x true).card) :
    matchingPhysicalWalk n x (matchingRadialPhysicalState n j x true)=
      (radialMu n j x:ℂ) •matchingRadialPhysicalState n j x false+
      (radialBeta n j x:ℂ) •matchingRadialPhysicalState n (j+1) x true := by
  unfold matchingPhysicalWalk
  rw [matchingPhysicalSampler_radial_forward n j x hj]
  simp only [map_add,map_smul,matchingFreeCoin_radialState,Bool.not_true,Bool.not_false]

 theorem matchingPhysicalWalk_radial_down (n j : ℕ) (x : Cube n)
    (hj : j<min (colorSet x false).card (colorSet x true).card) :
    matchingPhysicalWalk n x (matchingRadialPhysicalState n (j+1) x false)=
      (radialBeta n j x:ℂ) •matchingRadialPhysicalState n j x false-
      (radialMu n j x:ℂ) •matchingRadialPhysicalState n (j+1) x true := by
  unfold matchingPhysicalWalk
  rw [matchingPhysicalSampler_radial_backward n j x hj]
  simp only [map_sub,map_smul,matchingFreeCoin_radialState,Bool.not_true,Bool.not_false]

#print axioms matchingPhysicalWalk_radial_up
#print axioms matchingPhysicalWalk_radial_down
end AiMath.Quantum.Hamming
