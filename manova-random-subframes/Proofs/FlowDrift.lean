module

public import Proofs.FlowChange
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

def speed (A : Mat ι) (s : ℝ) (z : ℂ) (b : Bits ι) :=
  (((1-s)⁻¹:ℝ):ℂ) • (z • (A*(1-mask 0 b)*A))

def driftCap (C : ℝ) := C^4 * (C^2*((1+C*C)^2*C^2))

namespace Good
variable (h : Good P γ s z C)
include h

theorem cancellation (hs : s < 1) (b : Bits ι) :
    ((1-s:ℝ):ℂ) • speed (M P γ s z b) s z b + ∑ k, delta (M P γ s z) b k =
      z^2 • Bias.drift (M P γ s z) b := by
  rw [speed,smul_smul,←Complex.ofReal_mul,mul_inv_cancel₀ (sub_pos.mpr hs).ne',
    Complex.ofReal_one,one_smul]
  have he : 1-mask 0 b = diagonal (fun k => sign b k true) := by
    ext i j
    by_cases h : i=j <;> simp [h,mask,sign,bit,one_apply]
  rw [he,Bias.drift,←Matrix.mul_assoc]
  ext i j
  rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.sum_apply,
    Finset.mul_sum,←sum_add_distrib,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_diagonal,mul_diagonal,delta,Matrix.sub_apply,h.replacement]
  unfold change ghost sign
  cases b k <;> simp [bit];ring

theorem drift_bound (b : Bits ι) :
    fro (z^2 • Bias.drift (M P γ s z) b) ≤ driftCap C*diagEnergy (M P γ s z b) := by
  let T := M P γ s z
  let A := T b
  have hc := h.pos
  have hh := pow_le_pow_left₀ (norm_nonneg A) (h.bound b) 2
  have he (i) : ‖ghost T b i‖ ≤ (1+C*C)*‖A i i‖ := by
    unfold ghost
    split
    · rw [norm_zero];positivity
    exact h.diag_size b i true
  have hg : fro (diagonal (ghost T b)*A) ≤ (1+C*C)^2*C^2*diagEnergy A := by
    rw [diagEnergy,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    simp only [diagonal_mul,norm_mul,mul_pow,←Finset.mul_sum]
    apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (he i) 2)
      ((row A i).trans hh) (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)).trans_eq
    ring
  have hh' : 0 ≤ fro (diagonal (ghost T b)*A) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hx := (fro_mul A _).trans (mul_le_mul hh hg hh' (sq_nonneg _))
  have hs : fro (z^2 • Bias.drift T b) = ‖z‖^4 * fro (Bias.drift T b) := by
    simp only [fro,Matrix.smul_apply,smul_eq_mul,norm_mul,norm_pow,mul_pow,←Finset.mul_sum,
      ←pow_mul,Nat.reduceMul]
  rw [hs]
  exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h.small 4) hx
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq
      (by unfold driftCap A T; ring)

theorem diag_jumps (b : Bits ι) :
    ∑ k, diagEnergy (delta (M P γ s z) b k) ≤ 2*(‖z‖*(1+C*C))^2*energy (M P γ s z b) := by
  let A := M P γ s z b
  have hh (k i : ι) : ‖delta (M P γ s z) b k i i‖^2 ≤
      (‖z‖*(1+C*C))^2*(‖A i k‖^4 + ‖A k i‖^4) := by
    have hc : ‖A i k‖^2*‖A k i‖^2 ≤ ‖A i k‖^4 + ‖A k i‖^4 := by
      nlinarith only [sq_nonneg (‖A i k‖^2-‖A k i‖^2), show 0 ≤ ‖A i k‖^2*‖A k i‖^2 by positivity]
    unfold A at *
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (h.jump_size b k i i) 2,
      mul_le_mul_of_nonneg_left hc (sq_nonneg (‖z‖*(1+C*C)))]
  refine (sum_le_sum (s:=univ) (fun k _ => sum_le_sum (s:=univ) fun i _ => hh k i)).trans_eq ?_
  simp only [←Finset.mul_sum,sum_add_distrib]
  rw [sum_comm (f:=fun k i => ‖A i k‖^4)]
  unfold energy A;ring

end Good


end Flow

end ManovaMoments
