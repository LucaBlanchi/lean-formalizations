module

public import Matrices.DiscreteImage
public import Matrices.ReducedExistence

@[expose] public section


namespace Matrices
open Submodule
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E]

theorem lattice_change_discrete (L : Submodule ℤ E) [DiscreteTopology L] (e : E ≃L[ℝ] F) :
    DiscreteTopology (L.map (e.toLinearMap.restrictScalars ℤ)) := by
  have := FiniteDimensional.proper ℝ E
  refine discrete_image_of_lift L _ ‖e.symm.toContinuousLinearMap‖ ?_
  intro x hx hnorm
  refine ⟨x,hx,rfl,?_⟩
  calc
    ‖x‖ = ‖e.symm (e x)‖ := by rw [e.symm_apply_apply]
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e x‖ := e.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ _ := (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans (by rw [mul_one])

omit [FiniteDimensional ℝ E] in
theorem lattice_change_full (L : Submodule ℤ E) (h : span ℝ (L : Set E) = ⊤)
    (e : E ≃L[ℝ] F) : span ℝ (L.map (e.toLinearMap.restrictScalars ℤ) : Set F) = ⊤ := by
  change span ℝ (e.toLinearMap '' (L : Set E)) = ⊤
  rw [← Submodule.map_span, h, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr e.surjective
end Matrices
