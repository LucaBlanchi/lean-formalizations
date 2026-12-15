module

public import Matrices.PrimeProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section


namespace Matrices
open Finset Real

theorem exists_prime_log_budget (P s : ℕ) (hP : 0 < P) :
    ∃ S : Finset ℕ, S.card=s ∧ (∀ p∈S,Nat.Prime p ∧ P<p) ∧
      log (∏ p∈S,p : ℕ) ≤ (s:ℝ)^2*log (2*(P:ℝ)) := by
  obtain ⟨S,hs,hpr,hprod⟩ := exists_prime_product P s hP
  refine ⟨S,hs,hpr,?_⟩
  have hP' : (0:ℝ) < P := Nat.cast_pos.mpr hP
  have hS : (0:ℝ) < (∏ p∈S,p : ℕ) := by
    exact_mod_cast prod_pos fun p hp => (hpr p hp).1.pos
  have hb : ((∏ p∈S,p : ℕ):ℝ) ≤ (((2:ℝ)^s*P)^s) := by exact_mod_cast hprod
  refine (log_le_log hS hb).trans ?_
  rw [log_pow,log_mul (by positivity) hP'.ne',log_pow,log_mul (by norm_num) hP'.ne']
  by_cases hs0 : s = 0
  · simp [hs0]
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hs0
  have hl : 0 ≤ log (P:ℝ) := log_nonneg (by exact_mod_cast hP)
  have hm : 0 ≤ ((s:ℝ)^2-s)*log (P:ℝ) :=
    mul_nonneg (by nlinarith) hl
  nlinarith only [hm]

/-- The selected primes respect a prescribed power-of-T modulus budget. -/
theorem exists_prime_power_budget (P s : ℕ) (hP : 0 < P) {T δ : ℝ} (hT : 0 < T)
    (hbudget : (s:ℝ)^2*log (2*(P:ℝ)) ≤ δ*log T) :
    ∃ S : Finset ℕ, S.card=s ∧ (∀ p∈S,Nat.Prime p ∧ P<p) ∧
      ((∏ p∈S,p : ℕ):ℝ) ≤ T^δ := by
  obtain ⟨S,hs,hpr,hlog⟩ := exists_prime_log_budget P s hP
  refine ⟨S,hs,hpr,?_⟩
  have hS : (0:ℝ) < (∏ p∈S,p : ℕ) := by
    exact_mod_cast prod_pos fun p hp => (hpr p hp).1.pos
  calc
    _ = exp (log ((∏ p∈S,p : ℕ):ℝ)) := (exp_log hS).symm
    _ ≤ exp (δ*log T) := exp_le_exp.mpr (hlog.trans hbudget)
    _ = T^δ := by rw [rpow_def_of_pos hT]; congr 1; ring

end Matrices
