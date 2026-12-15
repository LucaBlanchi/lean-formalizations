module

public import Matrices.MatrixJacobian
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section


/-! The volume factor of a two-sided change of matrix coordinates (§2). -/
namespace Matrices

open MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem matrix_transport_preimage (μ : Measure (Matrix ι κ ℝ)) [hμ : Measure.IsAddHaarMeasure μ]
    {R : Matrix ι ι ℝ} {S : Matrix κ κ ℝ} (hR : R.det ≠ 0) (hS : S.det ≠ 0)
    (s : Set (Matrix ι κ ℝ)) :
    μ (matrix_transport R S ⁻¹' s) =
      ENNReal.ofReal ((|R.det| ^ Fintype.card κ * |S.det| ^ Fintype.card ι)⁻¹) * μ s := by
  let hb : BorelSpace (Matrix ι κ ℝ) := inferInstanceAs (BorelSpace (ι → κ → ℝ))
  have hd : LinearMap.det (matrix_transport R S) ≠ 0 := by
    rw [matrix_transport_det]
    exact mul_ne_zero (pow_ne_zero _ hR) (pow_ne_zero _ hS)
  rw [@Measure.addHaar_preimage_linearMap _ _ _ _ hb _ μ hμ _ hd s, abs_inv, matrix_transport_abs_det]

end Matrices
