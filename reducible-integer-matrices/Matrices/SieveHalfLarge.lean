module

public import Matrices.SieveHalfGram
public import Matrices.SieveHalfParseval
public import Matrices.SieveHalfRational

@[expose] public section

namespace Matrices

open Finset

/-- Elementary additive large sieve, with logarithmic loss.
At most 90 percent of the residue classes may be occupied at each sieving prime. -/
theorem sieve_large {P S : Finset ℕ} {H : ℕ} (hH : 1 ≤ H)
    (hS : S ⊆ range H) (hp : ∀ p ∈ P, Nat.Prime p ∧ p^2 ≤ H)
    (hr : ∀ p ∈ P, 10 * (S.image (fun a => a%p)).card ≤ 9 * p) :
    (P.card:ℝ) * S.card ≤ 9 * H * (3 + 2 * Real.log H) := by
  let C := (H:ℝ) * (3 + 2 * Real.log H)
  have hl := Real.log_nonneg (show (1:ℝ) ≤ H by exact_mod_cast hH)
  have hC : 0 ≤ C := by unfold C; positivity
  let x (a : ↥(sieveFractions P)) : ℝ := a.val.2 / (a.val.1:ℝ)
  have h := sieve_duality (fun a k => sievePhase (x a) ^ k)
    (sieveFractions_separated hp).kernel hC S hS
  have hb : (P.card:ℝ) * ((S.card:ℝ)^2 / 9) ≤ C * S.card := by
    refine le_trans ?_ h
    let F (a : (Σ _ : ℕ, ℕ)) := ‖∑ k ∈ S, sievePhase (a.2 / (a.1:ℝ))^k‖^2
    change _ ≤ ∑ a : ↥(sieveFractions P), F a.val
    change _ ≤ ∑ a ∈ (sieveFractions P).attach, F a.val
    rw [sum_attach (sieveFractions P) F, sieveFractions, sum_sigma]
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun p hm => sieve_phase_lower (hp p hm).1.pos S (hr p hm)
  rcases Nat.eq_zero_or_pos S.card with hz | hz
  · rw [hz, Nat.cast_zero, mul_zero]; positivity
  · have hs : (0:ℝ) < S.card := by exact_mod_cast hz
    unfold C at hb
    exact le_of_mul_le_mul_right (by nlinarith) hs

end Matrices
