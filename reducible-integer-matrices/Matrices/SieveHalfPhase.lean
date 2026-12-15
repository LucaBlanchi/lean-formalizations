module

public import Matrices.SieveHalfSpacing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace Matrices

open Finset ComplexConjugate

noncomputable def sievePhase (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ))

lemma sievePhase_norm (t : ℝ) : ‖sievePhase t‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

lemma sievePhase_add (t s : ℝ) : sievePhase (t + s) = sievePhase t * sievePhase s := by
  unfold sievePhase
  rw [mul_add, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma sievePhase_conj (t : ℝ) : conj (sievePhase t) = sievePhase (-t) := by
  unfold sievePhase
  rw [← Complex.exp_conj]
  simp [map_ofNat]

lemma sievePhase_int (z : ℤ) : sievePhase z = 1 := by
  unfold sievePhase
  convert Complex.exp_int_mul_two_pi_mul_I z using 2
  push_cast
  ring

lemma sievePhase_fract (t : ℝ) : sievePhase (Int.fract t) = sievePhase t := by
  rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg, sievePhase_add, sievePhase_int, mul_one]

lemma sievePhase_pow (t : ℝ) (k : ℕ) : sievePhase t ^ k = sievePhase (t*k) := by
  induction k with
  | zero => simp [sievePhase]
  | succ k ih => rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, sievePhase_add]

lemma sievePhase_small {t : ℝ} (ht : Int.fract t ≤ 1/2) :
    4 * Int.fract t ≤ ‖sievePhase t - 1‖ := by
  rw [← sievePhase_fract t, sievePhase, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hp := Real.pi_pos
  have hd := Int.fract_nonneg t
  have h := Real.mul_le_sin (x := Real.pi * Int.fract t)
    (mul_nonneg hp.le hd) (by nlinarith)
  rw [show 2 / Real.pi * (Real.pi * Int.fract t) = 2 * Int.fract t by field_simp] at h
  simp only [show 2 * Real.pi * Int.fract t / 2 = Real.pi * Int.fract t by ring]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [le_abs_self (Real.sin (Real.pi * Int.fract t))]

lemma sievePhase_kernel (H : ℕ) {t : ℝ} (ht : 0 < Int.fract t) :
    ‖∑ k ∈ range H, sievePhase t ^ k‖ ≤ (Int.fract t)⁻¹ + (Int.fract (-t))⁻¹ := by
  let S := ∑ k ∈ range H, sievePhase t ^ k
  have hb : ‖S‖ * ‖sievePhase t - 1‖ ≤ 2 := by
    unfold S
    rw [← norm_mul, geom_sum_mul]
    exact (norm_sub_le _ _).trans (by rw [norm_pow, sievePhase_norm, one_pow, norm_one]; norm_num)
  have hc {a : ℝ} (ha : 0 < a) (h : 4 * a ≤ ‖sievePhase t - 1‖) : ‖S‖ ≤ a⁻¹ := by
    rw [← one_div, le_div_iff₀ ha]
    nlinarith [mul_le_mul_of_nonneg_left h (norm_nonneg S)]
  have hn : 0 < Int.fract (-t) := by rw [Int.fract_neg ht.ne']; linarith [Int.fract_lt_one t]
  by_cases hm : Int.fract t ≤ 1/2
  · exact le_add_of_le_of_nonneg (hc ht (sievePhase_small hm)) (by positivity)
  · refine le_add_of_nonneg_of_le (by positivity) (hc hn ?_)
    have h := sievePhase_small (t := -t) (by rw [Int.fract_neg ht.ne']; linarith)
    rw [← sievePhase_conj, show (1 : ℂ) = conj 1 by simp, ← map_sub, Complex.norm_conj] at h
    exact h

lemma SieveSeparated.kernel {ι : Type*} [Fintype ι] {H : ℕ} {x : ι → ℝ}
    (h : SieveSeparated H x) (i : ι) :
    ∑ j, ‖∑ k ∈ range H, sievePhase (x i) ^ k * conj (sievePhase (x j) ^ k)‖ ≤
      H * (3 + 2 * Real.log H) := by
  classical
  have ht := h.neg.sum_inv i
  simp only [show ∀ j, -x i - -x j = -(x i - x j) by intro j; ring] at ht
  simp_rw [map_pow, sievePhase_conj, ← mul_pow, ← sievePhase_add, ← sub_eq_add_neg]
  rw [← sum_erase_add _ _ (mem_univ i)]
  have he : sievePhase 0 = 1 := by simp [sievePhase]
  simp only [sub_self, he, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, Complex.norm_natCast]
  have hb : ∑ j ∈ univ.erase i, ‖∑ k ∈ range H, sievePhase (x i - x j) ^ k‖ ≤
      ∑ j ∈ univ.erase i, ((Int.fract (x i - x j))⁻¹ + (Int.fract (-(x i - x j)))⁻¹) := by
    refine sum_le_sum fun j hj => sievePhase_kernel H ?_
    exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one
      (h.fract (mem_erase.mp hj).1.symm)) (by positivity)
  rw [Finset.sum_add_distrib] at hb
  linarith [h.sum_inv i]
end Matrices
