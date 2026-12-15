module

public import Matrices.SieveHalfLarge
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

namespace Matrices

open Finset Real

/-- All but a specified set of bad primes are available; a logarithmic number of
exclusions still costs only two logarithms when log H and log X are comparable. -/
theorem sieve_half {D S : Finset ℕ} {H : ℕ} (hH : 1 < H)
    (hS : S ⊆ range H) (hr : ∀ p : ℕ, Nat.Prime p → p^2 ≤ H → p ∉ D →
      10 * (S.image (fun a => a%p)).card ≤ 9 * p) :
    (S.card:ℝ) * log 2 ≤ √H *
      ((9 * (3 + 2 * log H) + D.card) * log (√H) + log 2 + log (√H + 2)) := by
  let Q := Nat.primesLE ⌊√(H:ℝ)⌋₊
  let P := Q \ D
  have hp (p : ℕ) (hm : p ∈ P) : p.Prime ∧ p^2 ≤ H := by
    obtain ⟨hl, ha⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hm).1
    refine ⟨ha, ?_⟩
    have hh := Nat.le_floor_iff (show 0 ≤ √(H:ℝ) by positivity) |>.mp hl
    have hh' : (p:ℝ)^2 ≤ H := by
      exact (pow_le_pow_left₀ (by positivity) hh 2).trans_eq (Real.sq_sqrt (by positivity))
    exact_mod_cast hh'
  have hu := sieve_large hH.le hS hp fun p hm =>
    hr p (hp p hm).1 (hp p hm).2 (mem_sdiff.mp hm).2
  have hcard : (S.card:ℝ) ≤ H := by
    exact_mod_cast (card_le_card hS).trans_eq (card_range _)
  have hc : (Q.card:ℝ) ≤ P.card + (D.card:ℝ) := by
    have : Q.card ≤ P.card + D.card := by
      have hh := card_sdiff_add_card_inter Q D
      have hi := card_le_card (inter_subset_right (s₁ := Q) (s₂ := D))
      unfold P
      omega
    exact_mod_cast this
  have hQ : (Q.card:ℝ) * S.card ≤ H * (9 * (3 + 2 * log H) + D.card) := by
    nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) S.card),
      mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg (α:=ℝ) D.card)]
  have hs : (1:ℝ) < √H := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ H by positivity), Real.sqrt_nonneg (H:ℝ), show (1:ℝ) < H by exact_mod_cast hH]
  have hlog := Real.log_pos hs
  have hlo : (√H - 1) * log 2 - log (√H + 2) ≤ (Q.card:ℝ) * log (√H) := by
    unfold Q
    rw [Nat.primesLE_card_eq_primeCounting]
    exact (div_le_iff₀ hlog).mp (Chebyshev.pi_ge' hs)
  have hpos : 0 ≤ log 2 + log (√H + 2) :=
    add_nonneg (log_nonneg (by norm_num)) (log_nonneg (by linarith))
  apply le_of_mul_le_mul_left _ (lt_trans zero_lt_one hs)
  rw [← mul_assoc (√H) (√H), ← pow_two, Real.sq_sqrt (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg (α:=ℝ) S.card),
    mul_le_mul_of_nonneg_right hQ hlog.le, mul_le_mul_of_nonneg_right hcard hpos]

end Matrices
