module

public import Matrices.AdjacentLogBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section


namespace Matrices
open Real

theorem entry_radius_ge_quarter {n : ℕ} (t : Fin (n+1) → ℝ) {T : ℝ}
    (hT : 1 ≤ T) (hL : 4*(n+1:ℝ)*log 2 ≤ log T)
    (hg : ∀ i j, j.val=i.val+1 → -log 2 ≤ t j-t i ∧
      t j-t i ≤ log T/(4*(n+1:ℝ))) (i j : Fin (n+1)) :
    T^((1:ℝ)/4) ≤ T*(exp (t j)/exp (t i)) := by
  have htpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hlog := log_nonneg hT
  have hd : 0 < 4*(n+1:ℝ) := by positivity
  have ha : 0 ≤ log T/(4*(n+1:ℝ)) := div_nonneg hlog hd.le
  have hc : log 2 ≤ log T/(4*(n+1:ℝ)) :=
    (le_div_iff₀ hd).mpr (by nlinarith [hL])
  have hb := fin_adjacent_abs_bound t ha (fun i j he =>
    abs_le.mpr ⟨le_trans (neg_le_neg hc) (hg i j he).1,(hg i j he).2⟩) i j
  have hn : (n:ℝ)*(log T/(4*(n+1:ℝ))) ≤ log T/4 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    have he : (n:ℝ)*(log T/(4*(n+1:ℝ)))*4 = (n:ℝ)/(n+1)*log T := by field_simp
    rw [he]
    exact mul_le_of_le_one_left hlog ((div_le_one (by positivity)).mpr (by linarith))
  have he : -(log T/4) ≤ t j-t i := by
    have h := (abs_le.mp (hb.trans hn)).2
    linarith
  calc
    T^((1:ℝ)/4) = exp (log T/4) := by rw [rpow_def_of_pos htpos]; congr 1; ring
    _ ≤ exp (log T-log T/4) := exp_le_exp.mpr (by linarith)
    _ = T*exp (-(log T/4)) := by rw [sub_eq_add_neg,exp_add,exp_log htpos]
    _ ≤ T*exp (t j-t i) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) htpos.le
    _ = _ := by rw [exp_sub]

end Matrices
