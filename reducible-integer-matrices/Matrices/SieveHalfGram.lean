module

public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace Matrices

open Finset ComplexConjugate

variable {ι : Type*} [Fintype ι] {H : ℕ} {C : ℝ}

lemma sieve_gram_estimate (f : ι → ℕ → ℂ)
    (h : ∀ i, ∑ j, ‖∑ k ∈ range H, f i k * conj (f j k)‖ ≤ C)
    (z : ι → ℂ) :
    ∑ k ∈ range H, ‖∑ i, z i * f i k‖ ^ 2 ≤ C * ∑ i, ‖z i‖ ^ 2 := by
  let G (i j : ι) := ∑ k ∈ range H, f i k * conj (f j k)
  have hs (i j : ι) : ‖G j i‖ = ‖G i j‖ := by
    have hc : G j i = conj (G i j) := by
      unfold G
      simp only [map_sum, map_mul, starRingEnd_self_apply]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    rw [hc, Complex.norm_conj]
  have ha : ((∑ k ∈ range H, ‖∑ i, z i * f i k‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, z i * conj (z j) * G i j := by
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, map_mul]
    conv_rhs => rw [sum_comm]
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    unfold G
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  let A (i j : ι) := ‖z i‖ ^ 2 * ‖G i j‖
  have hb : ∑ i, ∑ j, A i j ≤ C * ∑ i, ‖z i‖ ^ 2 := by
    rw [mul_comm, sum_mul]
    refine sum_le_sum fun i _ => ?_
    unfold A
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)
  have hc : ∑ i, ∑ j, A j i ≤ C * ∑ i, ‖z i‖ ^ 2 := by rw [sum_comm]; exact hb
  calc
    _ = ‖∑ i, ∑ j, z i * conj (z j) * G i j‖ := by
      rw [← ha, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    _ ≤ ∑ i, ‖∑ j, z i * conj (z j) * G i j‖ := norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖z i * conj (z j) * G i j‖ := sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, (A i j + A j i) / 2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      unfold A
      rw [norm_mul, norm_mul, Complex.norm_conj, hs i j]
      nlinarith [mul_nonneg (sq_nonneg (‖z i‖ - ‖z j‖)) (norm_nonneg (G i j))]
    _ ≤ _ := by simp only [div_eq_mul_inv, ← Finset.sum_mul, sum_add_distrib]; linarith

lemma sieve_duality (f : ι → ℕ → ℂ)
    (h : ∀ i, ∑ j, ‖∑ k ∈ range H, f i k * conj (f j k)‖ ≤ C)
    (hC : 0 ≤ C) (S : Finset ℕ) (hS : S ⊆ range H) :
    ∑ i, ‖∑ k ∈ S, f i k‖ ^ 2 ≤ C * S.card := by
  let z i := conj (∑ k ∈ S, f i k)
  let g k := ∑ i, z i * f i k
  let B : ℝ := ∑ i, ‖∑ k ∈ S, f i k‖ ^ 2
  have he : ∑ k ∈ S, g k = (B:ℂ) := by
    unfold B g z
    rw [sum_comm]
    simp only [← mul_sum, Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]
  have hb : ∑ k ∈ S, ‖g k‖ ^ 2 ≤ C * B := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hS (by intros; positivity)) ?_
    have hi := sieve_gram_estimate f h z
    simpa only [g, B, z, Complex.norm_conj] using hi
  have hB : 0 ≤ B := by unfold B; exact sum_nonneg fun _ _ => sq_nonneg _
  have h1 : B ≤ ∑ k ∈ S, ‖g k‖ := by
    simpa only [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB] using
      (norm_sum_le S g)
  have hc : B^2 ≤ S.card * (C*B) := calc
    _ ≤ (∑ k ∈ S, ‖g k‖)^2 := by gcongr
    _ ≤ S.card * ∑ k ∈ S, ‖g k‖ ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun k => ‖g k‖)
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  rcases hB.eq_or_lt with hz | hp
  · change B ≤ _
    rw [← hz]
    positivity
  · change B ≤ _
    exact le_of_mul_le_mul_right (by nlinarith) hp
end Matrices
