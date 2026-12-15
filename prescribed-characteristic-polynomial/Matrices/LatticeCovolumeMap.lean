module

public import Mathlib.Algebra.Module.ZLattice.Covolume

@[expose] public section


/-! Covolumes under an invertible linear change of coordinates. -/
namespace Matrices
open MeasureTheory Module ZLattice ZSpan

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

theorem lattice_covolume_map (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (e : E ≃L[ℝ] E) (μ : Measure E) [μ.IsAddHaarMeasure] :
    covolume (L.map (e.toLinearMap.restrictScalars ℤ)) μ =
      |LinearMap.det e.toLinearMap| * covolume L μ := by
  have he : L.map (e.toLinearMap.restrictScalars ℤ) = ZLattice.comap ℝ L e.symm.toLinearMap := by
    ext x
    change (∃ y ∈ L, e y = x) ↔ e.symm x ∈ L
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
    · intro hx
      exact ⟨_,hx,e.apply_symm_apply x⟩
  let b := Free.chooseBasis ℤ L
  rw [he, covolume_eq_measure_fundamentalDomain _ _
    (ZLattice.isAddFundamentalDomain (b.ofZLatticeComap ℝ L e.symm.toLinearEquiv) μ),
    covolume_eq_measure_fundamentalDomain L μ (ZLattice.isAddFundamentalDomain b μ),
    Basis.ofZLatticeBasis_comap, ← map_fundamentalDomain]
  change (μ (e.toLinearMap '' _)).toReal = _
  rw [Measure.addHaar_image_linearMap, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

end Matrices
