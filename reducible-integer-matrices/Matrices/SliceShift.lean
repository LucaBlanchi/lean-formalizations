module

public import Matrices.SliceBound
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Group.LIntegral

@[expose] public section


open MeasureTheory Metric
open scoped ENNReal

namespace Matrices

/-- Translate an affine slice to its point nearest the origin. -/
theorem slice_bound_shift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Submodule ℝ E} [P.HasOrthogonalProjection] [MeasurableSpace P] [MeasurableAdd P]
    (ν : Measure P) [ν.IsAddLeftInvariant] (z : E) (R : ℝ) :
    (∫⁻ u : P, (closedBall (0 : E) R).indicator (fun _ => (1 : ℝ≥0∞)) (z + (u : E)) ∂ν)
      ≤ if ‖z - (P.orthogonalProjectionOnto z : E)‖ ≤ R then ν (closedBall (0 : P) R) else 0 := by
  let p : P := P.orthogonalProjectionOnto z
  have hz : ∀ u : P, inner ℝ (z - (p : E)) (u : E) = 0 := fun u =>
    (P.mem_orthogonal' _).mp (Submodule.sub_starProjection_mem_orthogonal (K := P) z) u u.property
  let f (u : P) := (closedBall (0 : E) R).indicator (fun _ => (1 : ℝ≥0∞)) (z - (p : E) + (u : E))
  have he : (∫⁻ u : P, f (p + u) ∂ν) = ∫⁻ u : P, f u ∂ν := lintegral_add_left_eq_self f p
  have heq (u : P) : z - (p : E) + ((p + u : P) : E) = z + (u : E) := by
    rw [Submodule.coe_add, ← add_assoc, sub_add_cancel]
  simp only [f, heq] at he
  exact he.le.trans (slice_bound ν hz R)

end Matrices
