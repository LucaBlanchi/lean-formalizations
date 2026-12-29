module

public import Proofs.Gradient
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℝ} {A : Mat ι} {z : ℂ}

def M (A : Mat ι) (p : ℝ) (z : ℂ) : Mat ι := of fun i j => mean p (item A p z i j)
def J (A : Mat ι) (p : ℝ) (z : ℂ) : Mat ι :=
  of fun i j => mean p (fun b => bit p (b i)*item A p z i j b)
def V (A : Mat ι) (p : ℝ) (z : ℂ) := E p (fun b => diagEnergy (K A p z b))
def U (A : Mat ι) (p : ℝ) (z : ℂ) := E p (fun b => energy (K A p z b))

theorem Density.q (h : Density p) : 0 ≤ p*(1-p) := mul_nonneg h.1 (sub_nonneg.mpr h.2)
theorem Density.le (_h : Density p) : p*(1-p) ≤ 1 := by nlinarith [sq_nonneg (p-1/2)]

omit [DecidableEq ι] in
theorem two_fourth (x y : ℂ) : ‖x‖^4 ≤ 8*‖y‖^4+8*‖x-y‖^4 := by
  have he : ‖x‖^2 ≤ 2*(‖x-y‖^2+‖y‖^2) := by
    nlinarith [sq_nonneg (‖x-y‖-‖y‖),pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add x y) 2]
  nlinarith [pow_le_pow_left₀ (sq_nonneg _) he 2,sq_nonneg (‖x-y‖^2-‖y‖^2)]

namespace Small
variable (h : Small A p z)
include h

theorem V_pos : 0 ≤ V A p z := E_pos h.density (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
theorem U_pos : 0 ≤ U A p z := E_pos h.density (fun _ =>
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity)

theorem identity : M A p z - A = z • (A * J A p z) := by
  rw [sub_eq_iff_eq_add'];apply Matrix.ext
  intro i j
  change mean p _ = _
  rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,←mean_const ι p (A i j)]
  simp only [J,of_apply,← mean_mul]
  rw [←mean_sum,←mean_mul,←mean_add]
  congr 1
  funext b
  have he := congrArg (fun B : Mat ι => B i j)
    (resolvent_eq h.contraction (mask_bound h.density b) h.half)
  change resolvent A (mask p b) z i j = (A + z • (A*mask p b * resolvent A (mask p b) z)) i j at he
  rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply] at he
  simpa only [item,K,mask,
    mul_diagonal,mul_assoc] using he

theorem J_estimate : fro (J A p z) ≤ 1/625 * V A p z := by
  have he := E_mono h.density h.trace_jump
  rw [E_mul] at he
  simp only [E_sum] at he
  refine le_trans ?_ he
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [J,of_apply,ibp,norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.density.q]
  exact (pow_le_pow_left₀ (mul_nonneg h.density.q (norm_nonneg _)) (mul_le_of_le_one_left
    (norm_nonneg _) h.density.le) 2).trans (mean_sq h.density _)

theorem drift : fro (M A p z - A) ≤ 1/625 * V A p z := by
  rw [h.identity]
  refine le_trans ?_ (h.J_estimate)
  refine le_trans ?_ ((fro_mul A (J A p z)).trans (mul_le_of_le_one_left
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (pow_le_one₀ (norm_nonneg _) h.contraction)))
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [Matrix.smul_apply,smul_eq_mul,norm_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left
    (norm_nonneg _) (by linarith [h.radius])) 2

theorem drift_diag : diagEnergy (M A p z) ≤ 1/625 * V A p z := by
  refine le_trans ?_ h.drift
  apply sum_le_sum
  intro i _
  refine le_trans ?_ (single_le_sum (f:=fun j => ‖(M A p z-A) i j‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i))
  simp [h.centered]

theorem drift_energy : energy (M A p z) ≤ 8*energy A + 72/625*V A p z := by
  have hh : energy (M A p z) ≤ 8*energy A + 72*fro (M A p z - A) := by
    unfold energy fro
    simp only [mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    have hb : ‖M A p z i j‖ ≤ 2 := by
      refine (norm_mean h.density (item A p z i j)).trans ?_
      simpa only [E_const,item] using E_mono h.density (fun b => h.bound_entry b i j)
    have hc : ‖M A p z i j - A i j‖ ≤ 3 := by
      linarith [norm_sub_le (M A p z i j) (A i j),(entry A i j).trans h.contraction]
    rw [Matrix.sub_apply]
    have he := pow_le_pow_left₀ (norm_nonneg _) hc 2
    linarith [two_fourth (M A p z i j) (A i j),
      mul_le_mul_of_nonneg_right he (sq_nonneg ‖M A p z i j - A i j‖)]
  linarith [h.drift]

end Small
end ManovaMoments
