module

public import Proofs.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The sharp leading coefficient in the uniform upper bound. -/
@[expose] public section
noncomputable section
namespace AMC.Simulation
open Finset
open scoped Classical

variable {m X : ℕ}


open Filter

theorem upper (ε : ℝ) (he : 0<ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, n≤X →
      (length n : ℝ)*Real.logb 2 (Real.logb 2 X) ≤ (1+ε)*Real.logb 2 X := by
  obtain ⟨m,hm⟩ := exists_nat_gt (15/ε)
  have hm' : 0<(m:ℝ) := (show 0<(15:ℝ)/ε by positivity).trans hm
  have hm₀ : 0<m := by exact_mod_cast hm'
  let W := (m^3+(m+2)*m^2+4)*(m+1)
  filter_upwards [eventually_ge_atTop (2^(2^W))] with X hx n hn
  let L := Nat.log 2 X
  let K := Nat.log 2 L
  have hL : 2^W ≤ L := Nat.le_log_of_pow_le (by decide) hx
  have hl : 0<L := (by positivity : 0<(2:ℕ)^W).trans_le hL
  have hK : W ≤ K := Nat.le_log_of_pow_le (by decide) hL
  have hx' : X<2^(L+1) := Nat.lt_pow_succ_log_self (by decide) X
  have h := uniform_cost hm₀ hl rfl hK (hn.trans_lt hx')
  have hf : (m:ℝ)*((length n:ℝ)*((K:ℝ)+1)) ≤ ((m:ℝ)+15)*L := by exact_mod_cast h
  have hlo : (L:ℝ) ≤ lg X := by
    simpa [lg_pow] using (lg_mono (by positivity : 0<(2:ℕ)^L)
      (Nat.pow_log_le_self 2 (show X ≠ 0 from (by positivity : 0<(2:ℕ)^(2^W)).trans_le hx |>.ne')))
  have hhi : lg X ≤ (L:ℝ)+1 := by
    simpa [lg_pow] using (lg_mono ((by positivity : 0<(2:ℕ)^(2^W)).trans_le hx) hx'.le)
  have ht : (L:ℝ)+1 ≤ (2:ℝ)^(K+1) := by
    exact_mod_cast (show L+1 ≤ 2^(K+1) from Nat.lt_pow_succ_log_self (by decide) L)
  have hlog : Real.logb 2 (lg X) ≤ K+1 := by
    have hu := Real.logb_le_logb_of_le (b:=2) (by norm_num)
      ((by positivity : 0<(L:ℝ)).trans_le hlo) (hhi.trans ht)
    rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)] at hu
    simpa using hu
  refine le_trans (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (length n))) ?_
  apply le_of_mul_le_mul_left _ hm'
  apply hf.trans
  rw [←mul_assoc]
  exact mul_le_mul (by nlinarith [(div_lt_iff₀ he).mp hm]) hlo (by positivity) (by positivity)

end AMC.Simulation
