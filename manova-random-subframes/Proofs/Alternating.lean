module

public import Proofs.Fourier
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Filter
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℝ} {A : Mat ι} {z : ℂ}

namespace Small

variable (h : Small A p z)
include h

theorem prefixSum (b : Bits ι) (n : ℕ) :
    K A p z b * mask p b =
    ∑ t ∈ range n, z^t • (A*mask p b)^(t+1) +
    (z • (A*mask p b))^n * (K A p z b * mask p b) := by
  have ht : K A p z b * mask p b = A*mask p b +
      (z • (A * mask p b)) * (K A p z b * mask p b) := by
    unfold K
    nth_rw 1 [resolvent_eq h.contraction (mask_bound h.density b) h.half]
    rw [
      add_mul,smul_mul_assoc,smul_mul_assoc,Matrix.mul_assoc (A * mask p b)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_assoc]
    nth_rw 1 [ih]
    congr 1
    nth_rw 1 [ht]
    rw [mul_add,pow_succ (z • _),Matrix.mul_assoc,smul_pow z (A * mask p b) n,
      smul_mul_assoc,pow_succ (A * mask p b) n]

theorem tail (b : Bits ι) (n : ℕ) :
    ‖trace ((z • (A*mask p b))^n * (K A p z b * mask p b))‖ ≤
      (Fintype.card ι:ℝ)*(2*(1/2)^n) := by
  have hB := mask_bound h.density b
  have hab : ‖z • (A*mask p b)‖ ≤ 1/2 := by
    rw [norm_smul]
    exact (mul_le_mul h.half ((norm_mul_le _ _).trans
      ((mul_le_mul h.contraction hB (norm_nonneg _) zero_le_one).trans (le_refl _)))
      (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have he : ‖K A p z b * mask p b‖ ≤ 2 :=
    (norm_mul_le _ _).trans ((mul_le_mul (h.bound b) hB (norm_nonneg _) (by norm_num)).trans (by norm_num))
  have hb : ‖(z • (A*mask p b))^n * (K A p z b * mask p b)‖ ≤ 2*(1/2)^n := by
    cases isEmpty_or_nonempty ι with
    | inl h0 =>
      rw [Subsingleton.elim (_ * (K A p z b * _)) (0:Mat ι),norm_zero];positivity
    | inr h0 =>
      refine (norm_mul_le _ _).trans ?_
      rw [mul_comm (2:ℝ)]
      exact mul_le_mul ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hab n)) he
        (norm_nonneg _) (by positivity)
  rw [trace]
  refine (norm_sum_le _ _).trans ?_
  exact (sum_le_sum (s:=univ) (fun i _ => (entry _ i i).trans hb)).trans (by simp)

theorem approx (n : ℕ) :
    ‖∑ t ∈ range n, z^t * Alternating p A (t+1)‖ ≤
      (p*(1-p))^2 * energy A + (Fintype.card ι:ℝ)*(2*(1/2)^n) := by
  let f (b : Bits ι) := trace ((z • (A*mask p b))^n * (K A p z b * mask p b))
  have ht : trace (J A p z) = (∑ t ∈ range n, z^t * Alternating p A (t+1)) + mean p f := by
    have hu : trace (J A p z) = mean p (fun b => trace (K A p z b * mask p b)) := by
      simp only [trace,J,diag_apply,of_apply,mask,mul_diagonal,item,mul_comm (bit _ _),mean_sum]
    rw [hu]
    have hb (b : Bits ι) : trace (K A p z b * mask p b) =
        (∑ t ∈ range n, z^t * trace ((A * mask p b)^(t+1))) + f b := by
      rw [h.prefixSum b n,trace_add,trace_sum]
      simp only [trace_smul,smul_eq_mul,f]
    simp only [hb,mean_add,Alternating]
    congr 1
    simp only [mean, Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [←sub_eq_iff_eq_add.mpr ht]
  refine (norm_sub_le _ _).trans (add_le_add h.trace_bound ((norm_mean h.density f).trans ?_))
  exact (E_mono h.density (g:=fun _ => _) (fun b => h.tail b n)).trans (E_const ι p _).le

end Small

theorem alternating_bound (hp : Density p) (ha : ‖A‖ ≤ 1) (hd : ∀ i, A i i = 0) (r : ℕ) :
    ‖Alternating p A (r+1)‖ ≤ 100^r*((p*(1-p))^2 * energy A) := by
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have ht := ((hl.const_mul 2).const_mul (Fintype.card ι:ℝ)).const_add
    ((p*(1-p))^2 * energy A)
  have ht' := ht.const_mul (100^r)
  simp only [mul_zero,add_zero] at ht'
  refine ge_of_tendsto ht' ?_
  filter_upwards [eventually_gt_atTop r] with n hn
  exact coeff_bound hn (fun t => Alternating p A (t+1)) _
    fun z hz => Small.approx ⟨hp,ha,hd,hz⟩ n

end ManovaMoments
