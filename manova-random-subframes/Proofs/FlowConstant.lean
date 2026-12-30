module

public import Proofs.FlowBridge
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

def budget (C a : ℝ) := 2+overhead C a+32*pulse C/(1-a)

def constant (C a : ℝ) := C^24*factor C a*budget C a

theorem pulse_nonneg (C : ℝ) : 0 ≤ pulse C := by unfold pulse;positivity

theorem budget_bounds (C : ℝ) (ha : a<1) :
    2 ≤ budget C a ∧ overhead C a ≤ budget C a ∧ 32*pulse C/(1-a) ≤ budget C a := by
  have hh := overhead_one C ha
  have he := div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤32) (pulse_nonneg C)) (sub_pos.mpr ha).le
  unfold budget
  constructor
  · linarith
  constructor <;> linarith

theorem constant_pos (hc : 0 < C) (ha : a<1) : 0 < constant C a := by
  have hh := (budget_bounds C ha).1
  unfold constant factor;positivity

theorem factor_le (C : ℝ) (hp : 0 ≤ p) (hpa : p ≤ a) (ha : a<1) :
    factor C p ≤ factor C a := by
  have := sub_pos.mpr ha
  have := sub_pos.mpr (hpa.trans_lt ha)
  have := rate_nonneg C
  unfold factor;gcongr

theorem overhead_le (C : ℝ) (hpa : p ≤ a) (ha : a<1) :
    overhead C p ≤ budget C a := by
  apply le_trans _ (budget_bounds C ha).2.1
  have := sub_pos.mpr ha
  unfold overhead inflation;gcongr

theorem Safe.fine_le (h : Safe C γ p u e z) (hpa : p ≤ a) (ha : a<1) :
    2*fine C p z ≤ budget C a*‖u‖^2 := by
  have := sub_pos.mpr ha
  have := sub_pos.mpr (hpa.trans_lt ha)
  have := pulse_nonneg C
  calc
    _ ≤ 2*(pulse C*(4*‖u‖)^2/(1-a)) := by unfold fine;gcongr; exact h.size
    _ = 32*pulse C/(1-a)*‖u‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (budget_bounds C ha).2.2 (sq_nonneg _)

end Flow

end ManovaMoments
