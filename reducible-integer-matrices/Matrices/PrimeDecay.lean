module

public import Matrices.PrimeSqrtBudget

@[expose] public section


namespace Matrices
open Real Finset

theorem natural_power_decay {δ x c : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    {s : ℕ} (hs : c*x ≤ (s:ℝ)) : δ^s ≤ exp (log δ*c*x) := by
  rw [← rpow_natCast,rpow_def_of_pos hδ]
  apply exp_le_exp.mpr
  have h := mul_le_mul_of_nonpos_left hs (log_neg hδ hδ1).le
  nlinarith only [h]

/-- The selected primes give exponential decay in the square root of the logarithm. -/
theorem prime_sqrt_decay (P : ℕ) (hP : 0 < P) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {T : ℝ}, 0 < T → 16*log (2*(P:ℝ)) ≤ log T →
      ∃ S : Finset ℕ, (∀ p∈S,Nat.Prime p ∧ P<p) ∧
        ((∏ p∈S,p : ℕ):ℝ) ≤ T^((1:ℝ)/4) ∧ δ^S.card ≤ exp (-c*sqrt (log T)) := by
  let L := log (2*(P:ℝ))
  have hL : 0 < L := log_pos (by exact_mod_cast (show 1 < 2*P by omega))
  have hsqrt : 0 < sqrt L := sqrt_pos.mpr hL
  refine ⟨-log δ/(4*sqrt L),div_pos (neg_pos.mpr (log_neg hδ hδ1)) (by positivity),?_⟩
  intro T hT hl
  obtain ⟨S,hpr,hcard,hprod⟩ := exists_prime_sqrt_budget P hP hT hl
  refine ⟨S,hpr,hprod,?_⟩
  have hlog : 0 ≤ log T := le_trans (by dsimp [L] at hL; positivity) hl
  have he : sqrt (log T/(4*L))/2 = (1/(4*sqrt L))*sqrt (log T) := by
    rw [sqrt_div hlog,sqrt_mul (by norm_num)]
    rw [show (4:ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num : 0 ≤ (2:ℝ))]
    field_simp
  have hcard' : (1/(4*sqrt L))*sqrt (log T) ≤ (S.card:ℝ) := by
    rw [← he]
    exact hcard
  refine (natural_power_decay hδ hδ1 hcard').trans_eq ?_
  congr 1
  ring

end Matrices
