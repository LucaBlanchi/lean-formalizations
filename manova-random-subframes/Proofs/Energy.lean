module

public import Proofs.Drift
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℝ} {A : Mat ι} {z : ℂ}

namespace Small

variable (h : Small A p z)
include h

theorem V_control : V A p z ≤ p*(1-p)*U A p z /1000 := by
  have hh := sum_le_sum (fun i (_ : i ∈ univ) => var h.density (item A p z i i))
  rw [sum_add_distrib,←mul_sum] at hh
  have he := E_mono h.density h.trace_slope
  rw [E_mul,E_sum] at he
  have hg : V A p z ≤ diagEnergy (M A p z) + p*(1-p)*(1/2500 * U A p z) := by
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left he h.density.q) _)
    unfold V diagEnergy
    rw [E_sum]
    exact hh
  linarith [h.drift_diag,mul_nonneg h.density.q h.U_pos]

theorem U_control : U A p z ≤ 64*energy A := by
  have hh := sum_le_sum (fun i (_ : i ∈ univ) =>
    sum_le_sum (fun j (_ : j ∈ univ) => fourth h.density (item A p z i j)))
  simp only [sum_add_distrib,←mul_sum] at hh
  have he := E_mono h.density h.total_slope
  simp only [E_mul,E_sum] at he
  have hg : U A p z ≤ 4*energy (M A p z) + 72*(16/2500^2 * U A p z) := by
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 72)) _)
    simp only [U,E_sum,energy]
    exact hh
  linarith [h.drift_energy,h.V_control,
    mul_le_of_le_one_left h.U_pos h.density.le,h.U_pos]

theorem trace_bound : ‖trace (J A p z)‖ ≤ (p*(1-p))^2 * energy A := by
  have hi (i : ι) : ‖J A p z i i‖ ≤ p*(1-p)*(1/50*E p (fun b => ‖K A p z b i i‖^2)) := by
    rw [J,of_apply,ibp,norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.density.q]
    apply mul_le_mul_of_nonneg_left _ h.density.q
    refine (norm_mean h.density _).trans ?_
    rw [←E_mul]
    exact E_mono h.density fun b => by simpa only [sq,mul_assoc] using h.jump_bound b i i i
  rw [trace]
  refine ((norm_sum_le _ _).trans (sum_le_sum fun i _ => hi i)).trans ?_
  rw [←mul_sum,←mul_sum,←E_sum]
  change p*(1-p)*(1/50*V A p z) ≤ _
  have hx := mul_le_mul_of_nonneg_left h.U_control h.density.q
  have hy : V A p z ≤ p * (1-p) * energy A := by
    linarith [h.V_control,h.V_pos]
  have hw := mul_le_mul_of_nonneg_left hy h.density.q
  linarith [mul_nonneg h.density.q h.V_pos]

end Small
end ManovaMoments
