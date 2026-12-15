module

public import Matrices.TransportVolume
public import Matrices.MatrixMeasure

@[expose] public section


namespace Matrices
open MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem right_unimodular_preserving {S : Matrix ι ι ℝ} (h : |S.det| = 1) :
    MeasurePreserving (fun X : Matrix ι ι ℝ => X * S) (matrixVolume ι ι) (matrixVolume ι ι) := by
  have hs : S.det ≠ 0 := by intro hh; simp [hh] at h
  have hm : Measurable (fun X : Matrix ι ι ℝ => X * S) := by
    simpa [matrix_transport] using (matrix_transport (1 : Matrix ι ι ℝ) S).continuous_of_finiteDimensional.measurable
  refine ⟨hm, ?_⟩
  apply Measure.ext
  intro K hK
  rw [Measure.map_apply hm hK]
  have he := matrix_transport_preimage (matrixVolume ι ι) (R := 1) (by simp) hs K
  simpa [matrix_transport, h] using he
end Matrices
