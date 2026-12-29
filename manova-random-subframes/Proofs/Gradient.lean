module

public import Proofs.Update
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℝ} {A : Mat ι} {z : ℂ}

def diagEnergy (B : Mat ι) := ∑ i, ‖B i i‖^2

namespace Small
variable (h : Small A p z)
include h

theorem row_sq (b : Bits ι) (i : ι) : ∑ j, ‖K A p z b i j‖^2 ≤ 4 :=
  (row _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) (h.bound b) 2).trans (by norm_num))

theorem col_sq (b : Bits ι) (j : ι) : ∑ i, ‖K A p z b i j‖^2 ≤ 4 :=
  (col _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) (h.bound b) 2).trans (by norm_num))

theorem sq_jump (b : Bits ι) (i j k : ι) : ‖jump k (item A p z i j) b‖^2 ≤
    1/2500 * (‖K A p z b i k‖^2 * ‖K A p z b k j‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (h.jump_bound b i j k) 2).trans ?_
  exact le_of_eq (by ring)

theorem trace_jump (b : Bits ι) :
    ∑ i, ∑ j, ‖jump i (item A p z i j) b‖^2 ≤ 1/625 * diagEnergy (K A p z b) := by
  rw [diagEnergy,mul_sum]
  apply sum_le_sum
  intro i _
  refine (sum_le_sum (fun j (_ : j ∈ univ) => h.sq_jump b i j i)).trans ?_
  rw [←mul_sum,←mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left (h.row_sq b i) (sq_nonneg ‖K A p z b i i‖)]

theorem trace_slope (b : Bits ι) :
    ∑ i, slope (item A p z i i) b ≤ 1/2500 * energy (K A p z b) := by
  let B := K A p z b
  calc
    _ ≤ ∑ i, ∑ j, (1/5000*‖B i j‖^4 + 1/5000*‖B j i‖^4) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => (h.sq_jump b i i j).trans ?_
      unfold B
      nlinarith [sq_nonneg (‖K A p z b i j‖^2-‖K A p z b j i‖^2)]
    _ = _ := by
      simp only [sum_add_distrib,←mul_sum]
      rw [sum_comm (f:=fun i j => ‖B j i‖^4)]
      unfold energy B;ring

theorem local_slope (b : Bits ι) (i j : ι) : slope (item A p z i j) b ^ 2 ≤
    4/2500^2 * ∑ k, ‖K A p z b i k‖^2 * ‖K A p z b k j‖^4 := by
  let B := K A p z b
  have he := sum_mul_sq_le_sq_mul_sq (univ : Finset ι) (fun k => ‖B i k‖)
    (fun k => ‖B i k‖ * ‖B k j‖^2)
  have he' : (∑ k, ‖B i k‖^2 * ‖B k j‖^2)^2 ≤
      4 * ∑ k, ‖B i k‖^2 * ‖B k j‖^4 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.row_sq b i) (sum_nonneg fun _ _ => by positivity))
    have hh (t : ℝ) : (t^2)^2 = t^4 := by ring
    simpa only [← mul_assoc,← sq,mul_pow,hh] using he
  have hh := sum_le_sum (fun k (_ : k ∈ univ) => h.sq_jump b i j k)
  rw [←mul_sum] at hh
  refine (pow_le_pow_left₀ (slope_pos _ _) hh 2).trans ?_
  rw [mul_pow]
  unfold B at he'
  linarith

theorem total_slope (b : Bits ι) :
    ∑ i, ∑ j, slope (item A p z i j) b ^ 2 ≤ 16/2500^2 * energy (K A p z b) := by
  refine (sum_le_sum fun i (_ : i ∈ univ) =>
    sum_le_sum fun j (_ : j ∈ univ) => h.local_slope b i j).trans ?_
  simp only [←mul_sum]
  rw [sum_comm]
  unfold energy
  conv_rhs => rhs; rw [sum_comm]
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro j _
  rw [sum_comm,mul_sum,mul_sum]
  apply sum_le_sum
  intro k _
  rw [←sum_mul]
  linarith [mul_le_mul_of_nonneg_right (h.col_sq b k) (show 0 ≤ ‖K A p z b k j‖^4 by positivity)]

end Small
end ManovaMoments
