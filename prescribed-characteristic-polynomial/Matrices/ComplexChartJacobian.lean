module

public import Matrices.MatrixJacobian
public import Matrices.TransportVolume
public import Matrices.MatrixMeasure
public import Matrices.MatrixKernel

@[expose] public section

namespace Matrices
open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise

/-- Fixing the top rows leaves a right multiplication on the bottom rows. -/
theorem bottom_rows_jacobian (a : ℕ)
    (H : Matrix (Fin a ⊕ Fin a) (Fin a ⊕ Fin a) ℝ) :
    LinearMap.det (matrix_transport (1 : Matrix (Fin a) (Fin a) ℝ) H) = H.det^a := by
  rw [matrix_transport_det, Matrix.det_one, one_pow, one_mul, Fintype.card_fin]

/-- The volume conversion for the bottom rows has the required exponent a. -/
theorem bottom_rows_volume (a : ℕ)
    {H : Matrix (Fin a ⊕ Fin a) (Fin a ⊕ Fin a) ℝ} (hH : H.det ≠ 0)
    (s : Set (Matrix (Fin a) (Fin a ⊕ Fin a) ℝ)) :
    matrixVolume (Fin a) (Fin a ⊕ Fin a) ((fun X => X * H) ⁻¹' s) =
      ENNReal.ofReal ((|H.det|^a)⁻¹) * matrixVolume (Fin a) (Fin a ⊕ Fin a) s := by
  simpa only [Set.preimage, matrix_transport_apply, Matrix.one_mul, Matrix.det_one, abs_one, one_pow,
    one_mul, Fintype.card_fin] using
    matrix_transport_preimage (matrixVolume (Fin a) (Fin a ⊕ Fin a))
      (R := 1) (S := H) (by simp) hH s

end Matrices

namespace Matrices
open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise

/-- The positive-integral form of the change of bottom-row coordinates. -/
theorem bottom_rows_lintegral (a : ℕ)
    {H : Matrix (Fin a ⊕ Fin a) (Fin a ⊕ Fin a) ℝ} (hH : H.det ≠ 0)
    (f : Matrix (Fin a) (Fin a ⊕ Fin a) ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ X, f (X * H) ∂matrixVolume (Fin a) (Fin a ⊕ Fin a)) =
      ENNReal.ofReal ((|H.det|^a)⁻¹) *
        ∫⁻ X, f X ∂matrixVolume (Fin a) (Fin a ⊕ Fin a) := by
  let hb : BorelSpace (Matrix (Fin a) (Fin a ⊕ Fin a) ℝ) :=
    inferInstanceAs (BorelSpace (Fin a → (Fin a ⊕ Fin a) → ℝ))
  let F := matrix_transport (1 : Matrix (Fin a) (Fin a) ℝ) H
  have hd : LinearMap.det F ≠ 0 := by
    rw [bottom_rows_jacobian]
    exact pow_ne_zero _ hH
  have he := @Measure.map_linearMap_addHaar_eq_smul_addHaar _ _ _ _ hb _
    (matrixVolume (Fin a) (Fin a ⊕ Fin a))
    (matrixVolume_isAddHaarMeasure (Fin a) (Fin a ⊕ Fin a)) F hd
  have hmF : Measurable F := by
    change Measurable (fun X : Matrix (Fin a) (Fin a ⊕ Fin a) ℝ => (1 : Matrix (Fin a) (Fin a) ℝ) * X * H)
    exact measurable_rect_mul (measurable_rect_mul measurable_const measurable_id) measurable_const
  have hm := MeasureTheory.lintegral_map (μ := matrixVolume (Fin a) (Fin a ⊕ Fin a)) hf hmF
  rw [he,lintegral_smul_measure] at hm
  rw [bottom_rows_jacobian,abs_inv,abs_pow] at hm
  simpa only [F,matrix_transport_apply,Matrix.one_mul,smul_eq_mul] using hm.symm

end Matrices
