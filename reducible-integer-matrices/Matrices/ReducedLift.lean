module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Algebra.Order.Round

@[expose] public section


/-! Rounding the lift of a projected vector in the reduction step of §2. -/
namespace Matrices

open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem exists_reduced_lift (x y : E) :
    ∃ z : ℤ, ∃ t : ℝ, |t| ≤ 1 / 2 ∧
      y - z • x = ((ℝ ∙ x)ᗮ.orthogonalProjectionOnto y : E) + t • x := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp ((ℝ ∙ x).orthogonalProjectionOnto y).property
  refine ⟨round a, a - round a, abs_sub_round a, ?_⟩
  rw [← Submodule.starProjection_apply, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_apply, ← ha, sub_smul, Int.cast_smul_eq_zsmul,
    ← add_sub_assoc, sub_add_cancel]

end Matrices
