module

public import Matrices.LogRegionBound

@[expose] public section


namespace Matrices
open Real

theorem reduced_log_gap (x y : ℝ)
    (h : Real.sqrt 3 / 2 * exp x ≤ exp y) : -log 2 ≤ y-x := by
  have hr : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
  have he : exp x ≤ 2*exp y := by nlinarith [exp_pos x]
  have hl := log_le_log (exp_pos x) he
  rw [log_exp, log_mul (by norm_num) (exp_pos y).ne', log_exp] at hl
  linarith

theorem reduced_log_region {k l : ℕ} {x : Fin (k+1) → ℝ} {y : Fin (l+1) → ℝ}
    {T B D : ℝ} (hd : |(∑ i, x i)+∑ j, y j| ≤ D)
    (hx : ∀ i, |x i| ≤ B*log T) (hy : ∀ j, |y j| ≤ B*log T)
    (hg : ∀ i : Fin k, sqrt 3/2*exp (x i.castSucc) ≤ exp (x i.succ))
    (hg' : ∀ j : Fin l, sqrt 3/2*exp (y j.castSucc) ≤ exp (y j.succ)) :
    (x,y) ∈ logRegion k l T B D (log 2) := by
  exact ⟨hd,hx,hy,fun i => reduced_log_gap _ _ (hg i),
    fun j => reduced_log_gap _ _ (hg' j)⟩
end Matrices
