module

public import AiMath.QuantumHammingPacketBump

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

theorem packetBump_nonneg (x : ℝ) : 0 ≤ packetBump x := packetBumpData.nonneg

theorem packetBump_le_one (x : ℝ) : packetBump x ≤ 1 := packetBumpData.le_one

theorem packetBump_hasCompactSupport : HasCompactSupport packetBump :=
  packetBumpData.hasCompactSupport

theorem packetBump_plateau {x : ℝ} (hx : (11/8:ℝ) ≤ x ∧ x ≤ 13/8) :
    packetBump x=1 := by
  apply packetBumpData.one_of_mem_closedBall
  change dist x (3/2:ℝ) ≤ (1/8:ℝ)
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith [hx.1,hx.2]

#print axioms packetBump_plateau
end
end AiMath.Quantum.Hamming
