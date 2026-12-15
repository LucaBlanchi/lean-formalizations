module

public import Matrices.ProjectedLogWindow
public import Matrices.HeightMinima

@[expose] public section


namespace Matrices
open Submodule Module Real

theorem section_log_window {m n : ℕ} (W : Submodule ℚ (Fin m → ℚ))
    {v w : Fin (n+1) → euclideanSpan W} {u : Fin (n+1) → Fin (n+1) → ℝ}
    (h : ReducedFrame v w u) (hv : LinearIndependent ℝ v)
    (hs : span ℤ (Set.range v) = euclideanSection W) (i : Fin (n+1)) :
    |log ‖w i‖| ≤ log (rationalHeight W) + (n+1 : ℝ) * (n * log 2) := by
  have hspan : span ℝ (Set.range v) = ⊤ := by
    apply top_unique
    rw [← euclideanSection_span W, ← hs]
    exact span_le.mpr (span_le_restrictScalars ℤ ℝ _)
  have hd : finrank ℚ W = n+1 := by
    rw [← euclideanSpan_finrank W]
    have he := finrank_span_eq_card hv
    rwa [hspan, finrank_top, Fintype.card_fin] at he
  have hh := rationalHeight_eq W h hv hd hs
  have hm : 1 ≤ ‖v 0‖ := section_minimum W (by rw [← hs]; exact subset_span (Set.mem_range_self _))
    (hv.ne_zero 0)
  rw [h.first_eq] at hm
  have hf : - (0:ℝ) ≤ log ‖w 0‖ := by simpa using log_nonneg hm
  have hp := h.log_window (A := 0) (B := log (rationalHeight W)) (by simp)
    (log_nonneg (one_le_rationalHeight W)) hf (by rw [← hh]) i
  simpa using hp
end Matrices
