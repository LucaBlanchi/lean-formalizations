module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section


/-! Full span after projection and distance to a subspace. -/
namespace Matrices
open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem projection_full (Γ : Submodule ℤ E) (P : Submodule ℝ E)
    (h : span ℝ (Γ : Set E) = ⊤) :
    span ℝ (Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ) : Set Pᗮ) = ⊤ := by
  let p := Pᗮ.orthogonalProjectionOnto.toLinearMap
  change span ℝ (p '' (Γ : Set E)) = ⊤
  rw [← Submodule.map_span, h, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr fun y =>
    ⟨y, Pᗮ.orthogonalProjectionOnto_mem_subspace_eq_self y⟩

theorem norm_sub_projection (P : Submodule ℝ E) (z : E) :
    ‖z - (P.orthogonalProjectionOnto z : E)‖ = ‖Pᗮ.orthogonalProjectionOnto z‖ := by
  change _ = ‖Pᗮ.starProjection z‖
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_apply]

end Matrices
