module

public import Matrices.ProjectedMinimum
public import Matrices.LogWindow

@[expose] public section


namespace Matrices
open Real Submodule Module

theorem ReducedFrame.first_eq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {v w : Fin (n+1) → E} {u : Fin (n+1) → Fin (n+1) → ℝ}
    (h : ReducedFrame v w u) : v 0 = w 0 := by
  rw [h.repr 0, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _), h.diag, one_smul]
  intro i _ hi
  rw [h.lower _ _ (lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hi)), zero_smul]

variable {m n : ℕ} (W : Submodule ℚ (Fin m → ℚ))
    {v w : Fin (n+1) → (euclideanSpan W)ᗮ} {u : Fin (n+1) → Fin (n+1) → ℝ}

theorem projected_log_window (h : ReducedFrame v w u) (hv : LinearIndependent ℝ v)
    (hs : span ℤ (Set.range v) = projectedLattice W) (i : Fin (n+1)) :
    |log ‖w i‖| ≤ (n+1 : ℝ) * (log (rationalHeight W) + n * log 2) := by
  have hspan : span ℝ (Set.range v) = ⊤ := by
    apply top_unique
    rw [← projectedLattice_span W, ← hs]
    exact span_le.mpr (span_le_restrictScalars ℤ ℝ _)
  have hd : finrank ℝ (euclideanSpan W)ᗮ = n + 1 := by
    have he := finrank_span_eq_card hv
    rwa [hspan, finrank_top, Fintype.card_fin] at he
  have hw : w 0 ∈ projectedLattice W := by
    rw [← h.first_eq, ← hs]
    exact subset_span (Set.mem_range_self _)
  have ha := log_nonneg (one_le_rationalHeight W)
  have hf := log_le_log (inv_pos.mpr (rationalHeight_pos W))
    (projectedLattice_minimum W hw (h.nz 0))
  rw [log_inv] at hf
  have hp : log (∏ j, ‖w j‖) ≤ 0 := by
    rw [← h.covolume_eq hv hd hs, projectedLattice_covolume, log_inv]
    exact neg_nonpos.mpr ha
  simpa only [zero_add] using h.log_window ha le_rfl hf hp i

end Matrices
