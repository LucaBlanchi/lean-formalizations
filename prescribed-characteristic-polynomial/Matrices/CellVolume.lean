module

public import Matrices.AdaptedCell
public import Matrices.OrthogonalVolume

@[expose] public section


namespace Matrices
open MeasureTheory Submodule

/-- Product of covolumes via a product cell in orthogonal coordinates. -/
theorem cell_volume {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Submodule ℝ E} {Γ : AddSubgroup E} [Countable Γ]
    {u : Set E} {s : Set P} {t : Set Pᗮ} (hu : IsAddFundamentalDomain Γ u volume)
    (hs : ExactCell (sectionGroup Γ P) s)
    (ht : ExactCell (Γ.map Pᗮ.orthogonalProjectionOnto.toLinearMap.toAddMonoidHom) t)
    (hms : MeasurableSet s) (hmt : MeasurableSet t) :
    volume u = volume s * volume t := by
  have hm : MeasurableSet {x : E | P.orthogonalProjectionOnto x ∈ s ∧
      Pᗮ.orthogonalProjectionOnto x ∈ t} :=
    (hms.preimage P.orthogonalProjectionOnto.continuous.measurable).inter
      (hmt.preimage Pᗮ.orthogonalProjectionOnto.continuous.measurable)
  exact (hu.measure_eq (exactCell_fundamental (adapted_cell hs ht) hm volume)).trans
    (orthogonal_volume P hms hmt)
end Matrices
