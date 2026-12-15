module

public import Matrices.MatrixQRIntegral
public import Matrices.TransportVolume
public import Matrices.MatrixKernel
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section


/-! Left shears of a rectangular block have determinant one. -/
namespace Matrices
open MeasureTheory Matrix
open scoped ENNReal

variable {k l : ℕ} {U : Matrix (Fin k) (Fin k) ℝ}

theorem unit_shear_det (hdiag : ∀ i, U i i = 1) (hlower : ∀ i j, j < i → U i j = 0) :
    U.det = 1 := by
  have ht : U.IsUpperTriangular := fun {i j} h => hlower i j h
  rw [Matrix.det_of_isUpperTriangular ht]
  simp [hdiag]

theorem unit_shear_preserving (l : ℕ) (hdiag : ∀ i, U i i = 1)
    (hlower : ∀ i j, j < i → U i j = 0) :
    MeasurePreserving (fun X => U * X) (matrixVolume (Fin k) (Fin l))
      (matrixVolume (Fin k) (Fin l)) := by
  have hd := unit_shear_det hdiag hlower
  have hm : Measurable (fun X : Matrix (Fin k) (Fin l) ℝ => U * X) :=
    measurable_rect_mul measurable_const measurable_id
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs]
  simpa only [Set.preimage, matrix_transport_apply, Matrix.mul_one, hd, det_one, abs_one, one_pow, one_mul,
    inv_one, ENNReal.ofReal_one] using matrix_transport_preimage (matrixVolume (Fin k) (Fin l))
      (R := U) (S := 1) (by rw [hd]; exact one_ne_zero) (by simp) s

open scoped Matrix.Norms.Elementwise in
theorem lintegral_unit_shear (hdiag : ∀ i, U i i = 1) (hlower : ∀ i j, j < i → U i j = 0)
    (F : Matrix (Fin k) (Fin l) ℝ → ℝ≥0∞) :
    (∫⁻ X, F (U * X) ∂matrixVolume (Fin k) (Fin l)) =
      ∫⁻ X, F X ∂matrixVolume (Fin k) (Fin l) := by
  let T := matrix_transport U (1 : Matrix (Fin l) (Fin l) ℝ)
  have hd : LinearMap.det T ≠ 0 := by
    simp [T, matrix_transport_det, unit_shear_det hdiag hlower]
  have he : MeasurableEmbedding (fun X : Matrix (Fin k) (Fin l) ℝ => U * X) := by
    have ht : MeasurableEmbedding T :=
      (T.equivOfDetNeZero hd).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    rw [show (fun X : Matrix (Fin k) (Fin l) ℝ => U * X) = T by ext; simp [T]]
    exact ht
  exact (unit_shear_preserving l hdiag hlower).lintegral_comp_emb he F

theorem lintegral_unitUpper_mul (u : UpperPair k → ℝ)
    (F : Matrix (Fin k) (Fin l) ℝ → ℝ≥0∞) :
    (∫⁻ X, F (unitUpper u * X) ∂matrixVolume (Fin k) (Fin l)) =
      ∫⁻ X, F X ∂matrixVolume (Fin k) (Fin l) := by
  apply lintegral_unit_shear
  · intro i
    simp [unitUpper,qrEntry]
  · intro i j h
    simp [unitUpper,qrEntry,not_lt.mpr h.le,h.ne']

end Matrices
