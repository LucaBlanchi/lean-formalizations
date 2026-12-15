module

public import Matrices.ProjectedLogWindow

@[expose] public section


namespace Matrices
open Submodule Module Real

theorem covolume_log_window {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (L : Submodule ℤ E)
    {v w : Fin (n+1) → E} {u : Fin (n+1) → Fin (n+1) → ℝ}
    (h : ReducedFrame v w u) (hv : LinearIndependent ℝ v) (hd : finrank ℝ E = n+1)
    (hs : span ℤ (Set.range v) = L) {c D : ℝ} (hc : 0 < c)
    (hmin : ∀ x ∈ L, x ≠ 0 → c ≤ ‖x‖) (hvol : ZLattice.covolume L ≤ D)
    (i : Fin (n+1)) :
    |log ‖w i‖| ≤ max 0 (log D) + (n+1 : ℝ) * (max 0 (-log c) + n * log 2) := by
  have hw : w 0 ∈ L := by
    rw [← h.first_eq, ← hs]
    exact subset_span (Set.mem_range_self _)
  have he := log_le_log hc (hmin _ hw (h.nz 0))
  apply h.log_window (le_max_left _ _) (le_max_left _ _)
  · linarith [le_max_right (0:ℝ) (-log c)]
  · rw [← h.covolume_eq hv hd hs]
    have hp : 0 < ZLattice.covolume L := by
      rw [h.covolume_eq hv hd hs]
      exact Finset.prod_pos fun i _ => norm_pos_iff.mpr (h.nz i)
    exact (log_le_log hp hvol).trans (le_max_right _ _)
end Matrices
