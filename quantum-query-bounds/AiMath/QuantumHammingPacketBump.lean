module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped ContDiff
noncomputable section

def packetBumpData : ContDiffBump (3/2:ℝ) where
  rIn := 1/8
  rOut := 1/4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def packetBump : ℝ → ℝ := packetBumpData

/-- C∞ means the inner infinity of WithTop ℕ∞. It is not the analytic
order ω=top; a nonzero compactly supported profile must not require that. -/
theorem packetBump_smooth : ContDiff ℝ ∞ packetBump := by
  exact packetBumpData.contDiff

theorem packetBump_center : packetBump (3/2)=1 := by
  apply packetBumpData.one_of_mem_closedBall
  norm_num [Metric.mem_closedBall,packetBumpData]

theorem packetBump_band (x : ℝ) (hx : packetBump x ≠ 0) : 1≤x ∧ x≤2 := by
  have hm : x∈Function.support (packetBumpData : ℝ → ℝ) := hx
  rw [packetBumpData.support_eq] at hm
  change dist x (3/2:ℝ)<(1/4:ℝ) at hm
  rw [Real.dist_eq] at hm
  obtain ⟨hl,hu⟩ := abs_lt.mp hm
  constructor <;> linarith

/-- The profile hypotheses are inhabited by an actual nonzero smooth
function. Discrete and continuous L² normalizations are separate steps. -/
theorem exists_nonzero_smooth_packet :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧
      (∀ x, F x ≠ 0 → 1≤x ∧ x≤2) ∧ F (3/2)=1 := by
  exact ⟨packetBump,packetBump_smooth,packetBump_band,packetBump_center⟩

#print axioms exists_nonzero_smooth_packet

end
end AiMath.Quantum.Hamming
