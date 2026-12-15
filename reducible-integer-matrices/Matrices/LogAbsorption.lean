module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section


namespace Matrices
open Real

theorem absorb_log_constant {a b T : ℝ} (ha : 0 ≤ a) (hT : 2 ≤ T) :
    a+b*log T ≤ (a/log 2+b)*log T := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hl : log 2 ≤ log T := log_le_log (by norm_num) hT
  have hc : a ≤ (a/log 2)*log T := by
    calc
      a = (a/log 2)*log 2 := (div_mul_cancel₀ _ h2.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (div_nonneg ha h2.le)
  nlinarith

theorem exists_log_budget (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : ℝ, 2 ≤ T → a+b*log T ≤ B*log T := by
  refine ⟨a/log 2+b, add_nonneg (div_nonneg ha (log_nonneg (by norm_num))) hb, ?_⟩
  exact fun _ hT => absorb_log_constant ha hT
end Matrices
