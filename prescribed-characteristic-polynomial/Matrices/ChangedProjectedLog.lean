module

public import Matrices.ChangedProjectedBounds
public import Matrices.ProjectedLogWindow

@[expose] public section


namespace Matrices
open Real Submodule Module

variable {m n : ℕ} (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (W : Submodule ℚ (Fin m → ℚ))

/-- The window after a bounded change of ambient coordinates. -/
theorem changed_projected_log_window {C : ℝ} (hC : 1 ≤ C)
    (he : ‖e.toContinuousLinearMap‖ ≤ C) (hi : ‖e.symm.toContinuousLinearMap‖ ≤ C)
    {v w : Fin (n+1) → ((euclideanSpan W).map e.toLinearMap)ᗮ}
    {u : Fin (n+1) → Fin (n+1) → ℝ} (h : ReducedFrame v w u) (hv : LinearIndependent ℝ v)
    (hs : span ℤ (Set.range v) = changedProjectedLattice e W) (i : Fin (n+1)) :
    |log ‖w i‖| ≤ (n+1 : ℝ) * log C +
      (n+1 : ℝ) * (log (rationalHeight W) + log C + n * log 2) := by
  have hspan : span ℝ (Set.range v) = ⊤ := by
    apply top_unique
    rw [← changedProjectedLattice_span e W, ← hs]
    exact span_le.mpr (span_le_restrictScalars ℤ ℝ _)
  have hd : finrank ℝ ((euclideanSpan W).map e.toLinearMap)ᗮ = n + 1 := by
    have hh := finrank_span_eq_card hv
    rwa [hspan, finrank_top, Fintype.card_fin] at hh
  have hd' := (quotientChange e (euclideanSpan W)).toLinearEquiv.finrank_eq.trans hd
  have hw : w 0 ∈ changedProjectedLattice e W := by
    rw [← h.first_eq, ← hs]
    exact subset_span (Set.mem_range_self _)
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    ⟨⟨(w 0).val,0,fun h0 => h.nz 0 (Subtype.ext h0)⟩⟩
  have hp := rationalHeight_pos W
  have hc := zero_lt_one.trans_le hC
  have hmin : 1 / (rationalHeight W * C) ≤ ‖w 0‖ :=
    (one_div_le_one_div_of_le (mul_pos hp e.symm.norm_pos)
      (mul_le_mul_of_nonneg_left hi hp.le)).trans
        (changedProjectedLattice_minimum e W hw (h.nz 0))
  have hf := log_le_log (one_div_pos.mpr (mul_pos hp hc)) hmin
  rw [one_div,log_inv,log_mul hp.ne' hc.ne'] at hf
  have hprod : (∏ j, ‖w j‖) ≤ C ^ (n+1) := by
    rw [← h.covolume_eq hv hd hs]
    have hb := (changedProjectedLattice_covolume e W).2
    rw [hd'] at hb
    exact hb.trans ((div_le_self (by positivity) (one_le_rationalHeight W)).trans
      (pow_le_pow_left₀ (norm_nonneg _) he _))
  have hl := log_le_log (Finset.prod_pos fun j _ => norm_pos_iff.mpr (h.nz j)) hprod
  rw [log_pow, Nat.cast_add, Nat.cast_one] at hl
  exact h.log_window (add_nonneg (log_nonneg (one_le_rationalHeight W)) (log_nonneg hC))
    (mul_nonneg (by positivity) (log_nonneg hC)) hf hl i

end Matrices
