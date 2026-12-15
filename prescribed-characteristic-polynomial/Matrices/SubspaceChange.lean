module

public import Matrices.CovolumeComparison

@[expose] public section


namespace Matrices
open MeasureTheory Module ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E ≃L[ℝ] E) (P : Submodule ℝ E)

/-- Restricting a change of coordinates to a subspace does not increase its norm. -/
theorem submoduleMap_norm :
    ‖(e.submoduleMap P).toContinuousLinearMap‖ ≤ ‖e.toContinuousLinearMap‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  exact e.toContinuousLinearMap.le_opNorm x.val

theorem submoduleMap_symm_norm :
    ‖(e.submoduleMap P).symm.toContinuousLinearMap‖ ≤ ‖e.symm.toContinuousLinearMap‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  exact e.symm.toContinuousLinearMap.le_opNorm x.val

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem subspace_covolume_comparison (L : Submodule ℤ P) [DiscreteTopology L] [IsZLattice ℝ L] :
    (‖e.symm.toContinuousLinearMap‖ ^ finrank ℝ P)⁻¹ * covolume L ≤
      covolume (L.map ((e.submoduleMap P).toLinearMap.restrictScalars ℤ)) ∧
    covolume (L.map ((e.submoduleMap P).toLinearMap.restrictScalars ℤ)) ≤
      ‖e.toContinuousLinearMap‖ ^ finrank ℝ P * covolume L := by
  have hc := covolume_comparison L (e.submoduleMap P)
  have hp := (covolume_pos L volume).le
  refine ⟨le_trans ?_ hc.1, hc.2.trans ?_⟩
  · apply mul_le_mul_of_nonneg_right _ hp
    apply inv_anti₀ _ (pow_le_pow_left₀ (norm_nonneg _) (submoduleMap_symm_norm e P) _)
    rcases subsingleton_or_nontrivial P with h | h
    · simp [finrank_zero_of_subsingleton]
    · have := (e.submoduleMap P).injective.nontrivial
      exact pow_pos (e.submoduleMap P).symm.norm_pos _
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (submoduleMap_norm e P) _) hp

end Matrices
