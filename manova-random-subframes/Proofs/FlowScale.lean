module

public import Proofs.FlowDisk
public import Proofs.FlowIdentity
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

theorem bounded.mul (h : bounded C z) (h' : bounded K t) (hc : 0<C) (hk : 0<K) :
    bounded (C*K) (z*t) := by
  rw [bounded,norm_mul,one_div,mul_inv,←one_div,←one_div]
  exact ⟨mul_le_mul h.1 h'.1 (by positivity) (norm_nonneg _),
    mul_le_mul h.2 h'.2 (norm_nonneg _) hc.le⟩

theorem bounded.controls (h : bounded C z) (hc : 0<C) (n : ℕ) {x y : ℂ}
    (he : x = z*y) : ‖x‖^n ≤ C^n*‖y‖^n ∧ ‖y‖^n ≤ C^n*‖x‖^n := by
  have hh : y = z⁻¹*x := by rw [he,inv_mul_cancel_left₀ (h.ne hc)]
  constructor
  · rw [he,norm_mul,mul_pow]
    gcongr; exact h.2
  rw [hh,norm_mul,mul_pow]
  gcongr; exact (h.inv hc).2

def τ (γ p : ℝ) (z : ℂ) := (lft γ p z*mid γ p z)⁻¹

namespace Safe
variable (h : Safe C γ p u e z)
include h

theorem tau_size : bounded (C*C) (τ γ p z) :=
  (h.lb.mul h.db h.pos h.pos).inv (mul_pos h.pos h.pos)

theorem weight_size (i : Bool) : bounded (C*C) (w γ p z i) := by
  rw [w]
  split
  · rw [div_eq_mul_inv]
    exact h.db.mul (h.rb.inv h.pos) h.pos h.pos
  have hh := one_le_mul_of_one_le_of_one_le h.one h.one
  rw [bounded,norm_one]
  exact ⟨(one_div_le_one_div_of_le zero_lt_one hh).trans_eq (by norm_num),hh⟩

theorem total_size (i j : Bool) : bounded (C^6) (τ γ p z * w γ p z i * w γ p z j) := by
  have hc := mul_pos h.pos h.pos
  rw [show C^6 = C*C*(C*C)*(C*C) by ring]
  exact (h.tau_size.mul (h.weight_size i) hc hc).mul (h.weight_size j) (mul_pos hc hc) hc

end Safe

end Flow

end ManovaMoments
