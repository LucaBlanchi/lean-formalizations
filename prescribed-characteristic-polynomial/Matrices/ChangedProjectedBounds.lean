module

public import Matrices.ProjectedChangeLattice
public import Matrices.ProjectedMinimum
public import Matrices.CovolumeComparison

@[expose] public section


namespace Matrices
open Module Submodule ZLattice

variable {n : ℕ} (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (W : Submodule ℚ (Fin n → ℚ))

theorem changedProjectedLattice_covolume :
    (‖e.symm.toContinuousLinearMap‖ ^ finrank ℝ (euclideanSpan W)ᗮ)⁻¹ / rationalHeight W ≤
      covolume (changedProjectedLattice e W) ∧
    covolume (changedProjectedLattice e W) ≤
      ‖e.toContinuousLinearMap‖ ^ finrank ℝ (euclideanSpan W)ᗮ / rationalHeight W := by
  let Q := quotientChange e (euclideanSpan W)
  have hc := covolume_comparison (projectedLattice W) Q
  rw [projectedLattice_covolume] at hc
  rw [changedProjectedLattice_eq, div_eq_mul_inv, div_eq_mul_inv]
  have hp := (inv_pos.mpr (rationalHeight_pos W)).le
  refine ⟨le_trans ?_ hc.1, hc.2.trans ?_⟩
  · apply mul_le_mul_of_nonneg_right _ hp
    apply inv_anti₀ _ (pow_le_pow_left₀ (norm_nonneg _) (quotientChange_symm_norm e _) _)
    rcases subsingleton_or_nontrivial (euclideanSpan W)ᗮ with h | h
    · simp [finrank_zero_of_subsingleton]
    · have := Q.injective.nontrivial
      exact pow_pos Q.symm.norm_pos _
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (quotientChange_norm e _) _) hp

theorem changedProjectedLattice_minimum {y : ((euclideanSpan W).map e.toLinearMap)ᗮ}
    (hy : y ∈ changedProjectedLattice e W) (h0 : y ≠ 0) :
    1 / (rationalHeight W * ‖e.symm.toContinuousLinearMap‖) ≤ ‖y‖ := by
  rw [changedProjectedLattice_eq] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  let Q := quotientChange e (euclideanSpan W)
  have hx0 : x ≠ 0 := by
    intro he
    exact h0 (by rw [he,map_zero])
  have he : (rationalHeight W)⁻¹ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖Q x‖ := by
    calc
      _ ≤ ‖x‖ := projectedLattice_minimum W hx hx0
      _ = ‖Q.symm (Q x)‖ := by rw [Q.symm_apply_apply]
      _ ≤ ‖Q.symm.toContinuousLinearMap‖ * ‖Q x‖ := Q.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right (quotientChange_symm_norm e _) (norm_nonneg _)
  have hp := rationalHeight_pos W
  have hn := pos_of_mul_pos_left ((inv_pos.mpr hp).trans_le he) (norm_nonneg _)
  change 1 / (rationalHeight W * ‖e.symm.toContinuousLinearMap‖) ≤ ‖Q x‖
  rw [← div_div, one_div, div_le_iff₀ hn, mul_comm]
  exact he

end Matrices
