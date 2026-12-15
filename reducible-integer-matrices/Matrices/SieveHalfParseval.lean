module

public import Matrices.SieveHalfPhase
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

namespace Matrices

open Finset ComplexConjugate

lemma sievePhase_one_iff {t : ℝ} : sievePhase t = 1 ↔ ∃ z : ℤ, t = z := by
  refine ⟨fun h => ?_, by rintro ⟨z,rfl⟩; exact sievePhase_int z⟩
  obtain ⟨z,hz⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨z, Complex.ofReal_injective ?_⟩
  rw [Complex.ofReal_intCast]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  apply mul_left_cancel₀ (show (2 * Real.pi * Complex.I : ℂ) ≠ 0 by exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero)
  push_cast at hz
  linear_combination hz

lemma sieve_phase_orthogonal {p a b : ℕ} (ha : a < p) (hb : b < p) :
    ∑ j ∈ range p, sievePhase (j/(p:ℝ))^a * conj (sievePhase (j/(p:ℝ))^b) =
      if a=b then (p:ℂ) else 0 := by
  have hp : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  let t := ((a:ℝ)-b) / p
  have he (j : ℕ) : sievePhase (j/(p:ℝ))^a * conj (sievePhase (j/(p:ℝ))^b) =
      sievePhase t ^ j := by
    rw [sievePhase_pow, sievePhase_pow, sievePhase_conj, ← sievePhase_add, sievePhase_pow]
    unfold t
    congr 1
    ring
  simp_rw [he]
  by_cases hab : a=b
  · subst b
    simp [t,sievePhase]
  rw [ite_eq_right hab]
  have hne : sievePhase t ≠ 1 := by
    intro ht
    obtain ⟨z,hz⟩ := sievePhase_one_iff.mp ht
    have ha' : (a:ℝ) < p := by exact_mod_cast ha
    have hb' : (b:ℝ) < p := by exact_mod_cast hb
    have h1 : t < 1 := (div_lt_iff₀ hp).mpr (by linarith [(Nat.cast_nonneg (α:=ℝ) b)])
    have h2 : -1 < t := (lt_div_iff₀ hp).mpr (by linarith [(Nat.cast_nonneg (α:=ℝ) a)])
    rw [hz] at h1 h2
    have hz1 : z < 1 := by exact_mod_cast h1
    have hz2 : -1 < z := by exact_mod_cast h2
    rw [show z = 0 by omega, Int.cast_zero] at hz
    have hh := (div_eq_zero_iff.mp hz).resolve_right hp.ne'
    exact hab (by exact_mod_cast sub_eq_zero.mp hh)
  apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
  rw [geom_sum_mul, sievePhase_pow, zero_mul, sub_eq_zero]
  exact sievePhase_one_iff.mpr ⟨(a:ℤ)-b, by unfold t; push_cast; field_simp⟩

lemma sieve_phase_mod {p : ℕ} (hp : 0 < p) (a j : ℕ) :
    sievePhase (j/(p:ℝ)) ^ a = sievePhase (j/(p:ℝ)) ^ (a%p) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have he : sievePhase (j/(p:ℝ))^p = 1 := by
    rw [sievePhase_pow]
    exact sievePhase_one_iff.mpr ⟨j, by push_cast; field_simp⟩
  conv_lhs => rw [← Nat.mod_add_div a p, pow_add, pow_mul, he, one_pow, mul_one]

lemma sieve_phase_parseval {p : ℕ} (R : Finset ℕ) (hR : ∀ a ∈ R, a < p)
    (w : ℕ → ℝ) :
    ∑ j ∈ range p, ‖∑ a ∈ R, w a * sievePhase (j/(p:ℝ))^a‖^2 =
      (p:ℝ) * ∑ a ∈ R, w a ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow,
    ← Complex.mul_conj', map_sum, map_mul, Complex.conj_ofReal, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  have h (b : ℕ) (hb : b ∈ R) :
      ∑ j ∈ range p, (w b : ℂ) * sievePhase (j/(p:ℝ))^b *
        ((w a : ℂ) * conj (sievePhase (j/(p:ℝ))^a)) =
      (w a:ℂ) * w b * (if b=a then (p:ℂ) else 0) := by
    rw [← sieve_phase_orthogonal (hR b hb) (hR a ha), mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [sum_congr rfl h, sum_eq_single_of_mem a ha (by intros; simp_all)]
  simp [pow_two, mul_comm]

lemma sieve_phase_lower {p : ℕ} (hp : 0 < p) (S : Finset ℕ)
    (hr : 10 * (S.image (fun a => a%p)).card ≤ 9 * p) :
    (S.card:ℝ)^2 / 9 ≤ ∑ j ∈ Ico 1 p, ‖∑ k ∈ S, sievePhase (j/(p:ℝ))^k‖^2 := by
  let R := S.image (fun a => a%p)
  let w := fun a => ((S.filter (fun k => k%p = a)).card:ℝ)
  have hR : ∀ a ∈ R, a < p := by
    intro a ha
    obtain ⟨k, _, rfl⟩ := mem_image.mp ha
    exact Nat.mod_lt _ hp
  have hm : ∀ k ∈ S, k%p ∈ R := fun k hk => mem_image_of_mem _ hk
  have hw : ∑ a ∈ R, w a = (S.card:ℝ) := by
    simpa [w] using sum_fiberwise_of_maps_to hm (fun _ => (1:ℝ))
  have he (j : ℕ) : ∑ k ∈ S, sievePhase (j/(p:ℝ))^k =
      ∑ a ∈ R, w a * sievePhase (j/(p:ℝ))^a := by
    rw [← sum_fiberwise_of_maps_to hm]
    refine sum_congr rfl fun a _ => ?_
    have ha (k : ℕ) (hk : k ∈ S.filter (fun t => t%p = a)) :
        sievePhase (j/(p:ℝ))^k = sievePhase (j/(p:ℝ))^a := by
      rw [sieve_phase_mod hp k j, (mem_filter.mp hk).2]
    rw [sum_congr rfl ha, sum_const, nsmul_eq_mul]
    simp [w]
  have hq := sieve_phase_parseval R hR w
  simp_rw [← he] at hq
  rw [← sum_range_add_sum_Ico _ (show 1 ≤ p from hp), sum_range_one] at hq
  have he0 : sievePhase (↑(0:ℕ) / (p:ℝ)) = 1 := by simp [sievePhase]
  simp only [he0, one_pow, sum_const, nsmul_eq_mul, mul_one, Complex.norm_natCast] at hq
  have hc : (S.card:ℝ)^2 ≤ R.card * ∑ a ∈ R, w a ^ 2 := by
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hw] using
      sum_mul_sq_le_sq_mul_sq R (fun _ => (1:ℝ)) w
  have hr' : 10 * (R.card:ℝ) ≤ 9 * p := by exact_mod_cast hr
  have hh := mul_le_mul_of_nonneg_right hr'
    (show 0 ≤ ∑ a ∈ R, w a ^ 2 from sum_nonneg fun _ _ => sq_nonneg _)
  nlinarith
end Matrices
