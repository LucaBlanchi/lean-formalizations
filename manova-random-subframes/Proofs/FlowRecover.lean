module

public import Proofs.FlowActive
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

def loss (A : Mat ι) (e : ℂ) (b : Bits ι) :=
  variance A e b + offFourth A

theorem loss_nonneg (A : Mat ι) (e : ℂ) (b : Bits ι) : 0 ≤ loss A e b :=
  add_nonneg (variance_pos ..) (offFourth_pos _)

theorem loss_le (A : Mat ι) (b : Bits ι) : loss A 0 b ≤ Bias.cost A :=
  add_le_add (variance_zero A b) (fourth A)

def overhead (C p : ℝ) := 1+(1+C^2)*inflation C p

theorem overhead_one (C : ℝ) (hq : p < 1) : 1 ≤ overhead C p := by
  have := sub_pos.mpr hq
  unfold overhead inflation;exact le_add_of_nonneg_right (by positivity)

theorem Good.recover (h : Good P γ p z C) (hp : Density p) (hq : p < 1) :
    E p (fun b => Bias.cost (M P γ p z b)) ≤
      overhead C p * E p (fun b => loss (M P γ p z b) 0 b) := by
  refine (E_mono hp (fun b => upper_cost (h.bound b))).trans ?_
  unfold loss
  rw [E_add,E_mul,E_add,overhead,add_mul,one_mul]
  have hh := mul_le_mul_of_nonneg_left (h.full hp hq) (by positivity : 0 ≤ 1+C^2)
  have he := sub_pos.mpr hq
  have hw := E_pos hp (fun b => offFourth_pos (M P γ p z b))
  have hv := E_pos hp (fun b => variance_pos (M P γ p z b) 0 b)
  have hp' : 0 ≤ (1+C^2)*inflation C p := by unfold inflation;positivity
  linarith only [hh,hv,mul_nonneg hp' hw]

end Flow

end ManovaMoments
