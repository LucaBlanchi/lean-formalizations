module

public import Matrices.FrameBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section


namespace Matrices.ReducedFrame
open Real
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {v w : Fin (n+1) → E} {u : Fin (n+1) → Fin (n+1) → ℝ}

/-- The logarithmic window in §2 only requires a lower bound for the
first diagonal entry and an upper bound for the product. -/
theorem log_window (h : ReducedFrame v w u) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hfirst : -A ≤ log ‖w 0‖) (hprod : log (∏ i, ‖w i‖) ≤ B)
    (i : Fin (n+1)) :
    |log ‖w i‖| ≤ B + (n+1 : ℝ) * (A + n * log 2) := by
  have hp (j) := norm_pos_iff.mpr (h.nz j)
  have hl := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have hlb (j : Fin (n+1)) : -(A + n * log 2) ≤ log ‖w j‖ := by
    have hh := log_le_log (hp 0) (h.norm_w_le (Fin.zero_le j))
    rw [log_mul (by positivity) (hp j).ne', log_pow, Fin.val_zero, Nat.sub_zero] at hh
    have hj : (j.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    linarith [mul_le_mul_of_nonneg_right hj hl]
  rw [Real.log_prod (fun j _ => (hp j).ne')] at hprod
  have hs := Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ => hlb j)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hs
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hprod
  have hx : 0 ≤ A + n * log 2 := by positivity
  exact abs_le.mpr ⟨by linarith [hlb i, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hx],
    by linarith⟩
end Matrices.ReducedFrame
