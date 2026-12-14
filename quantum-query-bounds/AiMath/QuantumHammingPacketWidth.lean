module

public import AiMath.QuantumHammingBudgetSlack
public import Mathlib.Tactic

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

def packetWidth (L s D : ℝ) : ℝ := L*(s+Real.sqrt D)

theorem packetWidth_pos {L s D : ℝ} (hL : 0<L) (hs : 0<s) :
    0<packetWidth L s D := by unfold packetWidth; positivity

theorem packetWidth_ge_cubeScale {L s D : ℝ} (hL : 0≤L) :
    L*s≤packetWidth L s D := by
  unfold packetWidth
  nlinarith [Real.sqrt_nonneg D]

theorem packetWidth_ge_biasScale {L s d D : ℝ} (hL : 0≤L) (hs : 0≤s) (hdD : d≤D) :
    L*Real.sqrt d≤packetWidth L s D := by
  unfold packetWidth
  have hh := Real.sqrt_le_sqrt hdD
  nlinarith

theorem packetWidth_ge_sqrt_bias {L s d D : ℝ} (hL : 1≤L) (hs : 0≤s) (hdD : d≤D) :
    Real.sqrt d≤packetWidth L s D := by
  have hh := packetWidth_ge_biasScale (by linarith : 0≤L) hs hdD
  have hnon := Real.sqrt_nonneg d
  nlinarith

theorem bias_le_packetWidth_sq {L s d D : ℝ} (hL : 1≤L) (hs : 0≤s)
    (hd : 0≤d) (hdD : d≤D) : d≤(packetWidth L s D)^2 := by
  have hh := packetWidth_ge_sqrt_bias hL hs hdD
  have hsq := mul_self_le_mul_self (Real.sqrt_nonneg d) hh
  nlinarith [Real.sq_sqrt hd]

theorem packetWidth_upper {L s D n : ℝ} (hL : 0≤L) (hDn : D≤n) :
    packetWidth L s D≤L*(s+Real.sqrt n) := by
  unfold packetWidth
  gcongr

/-- Joint maximization of all walk-branch costs. Taking separate maxima
would lose the negative quadratic term and the leading n/2 coefficient. -/
theorem packetWidth_joint_budget {L s D a b c e n cost : ℝ}
    (hs : 0<s) (hD : 0≤D) (hL : 0≤L) (ha : 0≤a) (hn : n=s^3)
    (hcost : cost≤n/2-D^2/(4*n)+a*packetWidth L s D+b*D/s+c*s+e) :
    cost≤n/2+(((b+a*L/2)^2+a*L/2)+a*L+c)*s+e := by
  have hslack := joint_overhead_slack (s:=s) (D:=D) (a:=a*L) (b:=b)
    hs hD (mul_nonneg ha hL)
  rw [hn] at hcost ⊢
  dsimp only [packetWidth] at hcost
  linear_combination hcost+hslack

#print axioms bias_le_packetWidth_sq
#print axioms packetWidth_joint_budget
end
end AiMath.Quantum.Hamming
