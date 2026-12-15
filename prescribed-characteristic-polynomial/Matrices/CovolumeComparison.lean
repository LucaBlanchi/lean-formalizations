module

public import Matrices.LatticeCovolumeMap
public import Matrices.DetNormBound
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section


namespace Matrices
open MeasureTheory Module ZLattice

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Covolume distortion between Euclidean spaces of equal dimension. -/
theorem covolume_comparison (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (e : E ≃L[ℝ] F) :
    (‖e.symm.toContinuousLinearMap‖ ^ finrank ℝ E)⁻¹ * covolume L ≤
      covolume (L.map (e.toLinearMap.restrictScalars ℤ)) ∧
    covolume (L.map (e.toLinearMap.restrictScalars ℤ)) ≤
      ‖e.toContinuousLinearMap‖ ^ finrank ℝ E * covolume L := by
  let g : F ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ F).equiv (stdOrthonormalBasis ℝ E)
    (finCongr e.toLinearEquiv.finrank_eq.symm)
  let a := g.toContinuousLinearEquiv.trans e
  let Λ := ZLattice.comap ℝ L g.toContinuousLinearEquiv.toLinearMap
  have he : L.map (e.toLinearMap.restrictScalars ℤ) =
      Λ.map (a.toLinearMap.restrictScalars ℤ) := by
    ext y
    change (∃ x ∈ L, e x = y) ↔ ∃ z, g z ∈ L ∧ e (g z) = y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨g.symm x,by simpa using hx,by simp⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨g z,hz,rfl⟩
  have hg : covolume Λ = covolume L :=
    covolume_comap L volume volume (e := g.toContinuousLinearEquiv) g.measurePreserving
  have h₁ : ‖a.toContinuousLinearMap‖ = ‖e.toContinuousLinearMap‖ :=
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv e.toContinuousLinearMap g
  have h₂ : ‖a.symm.toContinuousLinearMap‖ = ‖e.symm.toContinuousLinearMap‖ :=
    ContinuousLinearMap.opNorm_linearIsometryEquiv_comp g.symm e.symm.toContinuousLinearMap
  have h := equiv_abs_det_bounds a
  rw [h₁,h₂,← e.toLinearEquiv.finrank_eq] at h
  rw [he, lattice_covolume_map Λ a volume, hg]
  have hp := (covolume_pos L volume).le
  exact ⟨mul_le_mul_of_nonneg_right h.1 hp,mul_le_mul_of_nonneg_right h.2 hp⟩

end Matrices
