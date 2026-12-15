module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section


open MeasureTheory Submodule

namespace Matrices

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Orthogonal coordinates have product volume. -/
theorem orthogonal_measurePreserving (P : Submodule ℝ E) :
    MeasurePreserving (fun x : E => (P.orthogonalProjectionOnto x, Pᗮ.orthogonalProjectionOnto x))
      volume volume := by
  simpa only [Function.comp_def, Submodule.orthogonalDecomposition_apply, WithLp.ofLp_toLp] using
    (WithLp.volume_preserving_ofLp P Pᗮ).comp P.orthogonalDecomposition.measurePreserving

/-- Volume of a rectangle in orthogonal subspaces. -/
theorem orthogonal_volume (P : Submodule ℝ E) {s : Set P} {t : Set Pᗮ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    volume {x : E | P.orthogonalProjectionOnto x ∈ s ∧ Pᗮ.orthogonalProjectionOnto x ∈ t} =
      volume s * volume t := by
  exact ((orthogonal_measurePreserving P).measure_preimage (hs.prod ht).nullMeasurableSet).trans
    (Measure.prod_prod s t)

end Matrices
