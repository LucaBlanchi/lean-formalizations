module

public import Matrices.RationalHeight
public import Matrices.CellVolume
public import Matrices.FullCell
public import Matrices.ProjectionFull
public import Matrices.ProjectionDiscrete

@[expose] public section


namespace Matrices
open Submodule MeasureTheory

theorem covolume_section_mul_projected {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ] (P : Submodule ℝ E)
    [DiscreteTopology (Γ.comap (P.subtype.restrictScalars ℤ))]
    [IsZLattice ℝ (Γ.comap (P.subtype.restrictScalars ℤ))]
    [DiscreteTopology (Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ))]
    [IsZLattice ℝ (Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ))] :
    ZLattice.covolume (Γ.comap (P.subtype.restrictScalars ℤ)) *
      ZLattice.covolume (Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)) =
      ZLattice.covolume Γ := by
  let L := Γ.comap (P.subtype.restrictScalars ℤ)
  let Δ := Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)
  have : Countable Γ.toAddSubgroup := inferInstanceAs (Countable Γ)
  obtain ⟨u,hmu,hu,_⟩ := full_cell Γ IsZLattice.span_top volume
  obtain ⟨s,hms,hs,_⟩ := full_cell L IsZLattice.span_top volume
  obtain ⟨t,hmt,ht,_⟩ := full_cell Δ IsZLattice.span_top volume
  have hf := exactCell_fundamental hu hmu volume
  have he := cell_volume (P := P) hf hs ht hms hmt
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume hf,
    ZLattice.covolume_eq_measure_fundamentalDomain L volume (exactCell_fundamental hs hms volume),
    ZLattice.covolume_eq_measure_fundamentalDomain Δ volume (exactCell_fundamental ht hmt volume)]
  simp only [measureReal_def, he, ENNReal.toReal_mul]

@[simp] theorem euclideanIntegerLattice_covolume (n : ℕ) :
    ZLattice.covolume (euclideanIntegerLattice n) = 1 := by
  let _ : IsZLattice ℝ (realIntegerLattice n) := by unfold realIntegerLattice; infer_instance
  have hg : MeasurePreserving (euclideanCoordinates n) volume volume :=
    PiLp.volume_preserving_ofLp (Fin n)
  exact (ZLattice.covolume_comap (realIntegerLattice n) volume volume hg).trans
    (realIntegerLattice_covolume n)

variable {n : ℕ} (W : Submodule ℚ (Fin n → ℚ))

noncomputable def projectedLattice : Submodule ℤ (euclideanSpan W)ᗮ :=
  (euclideanIntegerLattice n).map
    ((euclideanSpan W)ᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)

instance projectedLattice_discrete : DiscreteTopology (projectedLattice W) := by
  have : DiscreteTopology ((euclideanIntegerLattice n).comap
      ((euclideanSpan W).subtype.restrictScalars ℤ)) := euclideanSection_discrete W
  exact projection_discrete (euclideanIntegerLattice n) (euclideanSpan W) (euclideanSection_span W)

instance projectedLattice_isZLattice : IsZLattice ℝ (projectedLattice W) :=
  ⟨projection_full (euclideanIntegerLattice n) (euclideanSpan W) IsZLattice.span_top⟩

theorem projectedLattice_span : span ℝ (projectedLattice W : Set (euclideanSpan W)ᗮ) = ⊤ :=
  IsZLattice.span_top

theorem projectedLattice_covolume :
    ZLattice.covolume (projectedLattice W) = (rationalHeight W)⁻¹ := by
  let Γ := euclideanIntegerLattice n
  let P := euclideanSpan W
  have : DiscreteTopology (Γ.comap (P.subtype.restrictScalars ℤ)) := euclideanSection_discrete W
  have : IsZLattice ℝ (Γ.comap (P.subtype.restrictScalars ℤ)) := euclideanSection_isZLattice W
  have : DiscreteTopology (Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)) :=
    projectedLattice_discrete W
  have : IsZLattice ℝ (Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)) :=
    projectedLattice_isZLattice W
  exact eq_inv_of_mul_eq_one_right ((covolume_section_mul_projected Γ P).trans
    (euclideanIntegerLattice_covolume n))

end Matrices
