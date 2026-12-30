module

public import Proofs.FlowTangent
public import Proofs.FlowDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Flow
open Filter Topology Bias
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P A : Mat ι} {γ p s C K R a : ℝ} {e u z t : ℂ} {b : Bits ι}

def high (C : ℝ) := C+C*(1+C*C)
def baseRate (C : ℝ) := 4+2*C^2+3*driftCap C
def totalRate (C : ℝ) := baseRate C + tax (high C)
def pulse (C : ℝ) := 2*(1+C*C)^2

theorem drift_nonneg (C : ℝ) : 0 ≤ driftCap C := by unfold driftCap;positivity
theorem tax_nonneg (C : ℝ) : 0 ≤ tax C := by unfold tax edgeTax;positivity
theorem rate_nonneg (C : ℝ) : 0 ≤ totalRate C := by
  have := drift_nonneg C
  have := tax_nonneg (high C)
  unfold totalRate baseRate; positivity

namespace Good
variable (h : Good P γ s z C)
include h

theorem jump_budget (b : Bits ι) :
    ∑ k, extra (M P γ s z b) (delta (M P γ s z) b k) ≤ tax (high C)*Bias.cost (M P γ s z b) := by
  have hc := h.pos
  have h1 : C ≤ high C := le_add_of_nonneg_right (by positivity)
  have h2 : ‖z‖*(1+C*C) ≤ 1 + high C := by
    refine (mul_le_mul_of_nonneg_right h.small (by positivity : 0 ≤ 1+C*C)).trans ?_
    unfold high;linarith
  apply extra_total ((h.bound b).trans h1)
  exact fun k i j => (h.jump_size b k i j).trans (by gcongr)

theorem generator (hs : s < 1) (b : Bits ι) :
    |(1-s)*diffCost (M P γ s z b) (speed (M P γ s z b) s z b) +
      updates (fun c => Bias.cost (M P γ s z c)) b| ≤ totalRate C * Bias.cost (M P γ s z b) := by
  let T := M P γ s z
  let V := delta T b
  let A := T b
  have hu : updates (fun c => Bias.cost (T c)) b ≤ ∑ k, (diffCost A (V k) + extra A (V k)) := by
    refine sum_le_sum fun k _ => ?_
    simpa only [A,V,delta,add_sub_cancel] using cost_remainder A (V k)
  have hl : ∑ k, diffCost A (V k) ≤ updates (fun c => Bias.cost (T c)) b := by
    refine sum_le_sum fun k _ => ?_
    simpa only [A,V,delta,add_sub_cancel] using cost_lower A (V k)
  rw [sum_add_distrib] at hu
  have ht := cost_bound A (z^2 • Bias.drift T b) (h.bound b)
  have he : fro (z^2 • Bias.drift T b) ≤ driftCap C * Bias.cost A :=
    (h.drift_bound b).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (energy_nonneg _)) (drift_nonneg C))
  have hg : |(1-s)*diffCost A (speed A s z b)+∑ k, diffCost A (V k)| ≤
      baseRate C * Bias.cost A := by
    rw [diff_sum,h.cancellation hs]
    exact ht.trans (by unfold baseRate; linarith only [he])
  have ht' : 0 ≤ tax (high C) * Bias.cost A := mul_nonneg (tax_nonneg _) (cost_nonneg _)
  have hh : ∑ k, extra A (V k) ≤ tax (high C)*Bias.cost A := h.jump_budget b
  rw [abs_le,totalRate]
  change _ ≤ (1-s)*diffCost A (speed A s z b) + updates (fun c => Bias.cost (T c)) b ∧ _
  constructor <;> linarith only [ht',hh,(abs_le.mp hg).1,(abs_le.mp hg).2,hl,hu]

theorem diagonal (hs : s < 1) (b : Bits ι) :
    (1-s)*diagDiff (M P γ s z b) (speed (M P γ s z b) s z b) +
      updates (fun c => diagEnergy (M P γ s z c)) b ≤
        totalRate C * diagEnergy (M P γ s z b) + pulse C * ‖z‖^2 * Bias.cost (M P γ s z b) := by
  let T := M P γ s z
  let A := T b
  have hh : updates (fun c => diagEnergy (T c)) b =
      ∑ k, (diagDiff A (delta T b k) + diagEnergy (delta T b k)) := by
    refine sum_congr rfl fun k _ => ?_
    simpa only [A,delta,add_sub_cancel] using diag_diff A (delta T b k)
  rw [hh,sum_add_distrib,←add_assoc,diag_sum,h.cancellation hs]
  apply add_le_add
  · have he := diag_bound A (z^2 • Bias.drift T b)
    have ht : 1+driftCap C ≤ totalRate C := by
      unfold totalRate baseRate
      linarith [drift_nonneg C,tax_nonneg (high C),sq_nonneg C]
    refine he.trans ((add_le_add le_rfl (h.drift_bound b)).trans ?_)
    rw [←one_add_mul]
    exact mul_le_mul_of_nonneg_right ht (diag_nonneg _)
  refine (h.diag_jumps b).trans ?_
  rw [show 2*(‖z‖*(1+C*C))^2 = pulse C*‖z‖^2 by unfold pulse;ring]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (diag_nonneg _))
    (by unfold pulse;positivity)

end Good


end Flow

end ManovaMoments
