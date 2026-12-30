module

public import Proofs.FlowCost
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

theorem inactive (T : Bits ι → Mat ι) (p : ℝ) :
    E p (fun b => variance (T b) 0 b) =
      (1-p)*E p (fun b => ∑ i, ‖T (update b i false) i i‖^2) := by
  simp only [variance,sub_zero,E_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [←E_smooth p i (fun b => if b i then 0 else ‖T b i i‖^2),←E_mul]
  simp

def inflation (C p : ℝ) := (1+C*C)^2/(1-p)

theorem Good.full (h : Good P γ p z C) (hp : Density p) (hq : p < 1) :
    E p (fun b => diagEnergy (M P γ p z b)) ≤
      inflation C p * E p (fun b => variance (M P γ p z b) 0 b) := by
  rw [inactive,inflation,←mul_assoc,div_mul_cancel₀ _ (sub_pos.mpr hq).ne',←E_mul]
  refine E_mono hp fun b => ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have he := h.diag_size (update b i false) i (b i)
  rw [update_idem,update_eq_self] at he
  rw [←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) he _

end Flow

end ManovaMoments
