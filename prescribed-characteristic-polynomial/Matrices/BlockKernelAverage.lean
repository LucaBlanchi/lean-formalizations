module

public import Matrices.BlockBall
public import Matrices.MatrixKernel
public import Matrices.SumIntegral

@[expose] public section


/-! The single-block average on the product of a cube and the integral matrices. -/
namespace Matrices
open MeasureTheory
open scoped ENNReal

theorem block_kernel_average {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {B R : Matrix ι ι ℝ} {C S : Matrix κ κ ℝ}
    (hb : B ∈ integralBlock ι ι) (hc : C ∈ integralBlock κ κ)
    (hp : IsCoprime B.charpoly C.charpoly)
    (hR : R.det ≠ 0) (hS : S.det ≠ 0)
    (W : Matrix ι κ ℝ) {L : ℝ} (hL : 0 < L) :
    (∫⁻ y : Matrix ι κ ℝ × Matrix ι κ ℤ,
      {A : Matrix ι κ ℝ | frob A ≤ L}.indicator (fun _ => (1 : ℝ≥0∞))
        (R * (y.2.map (Int.cast : ℤ → ℝ) + (y.1 * C - B * y.1) + W) * S)
      ∂blockMeasure ((matrixVolume ι κ).restrict (matrixCube ι κ)) (Matrix ι κ ℤ)) =
      ENNReal.ofReal ((|R.det| ^ Fintype.card κ * |S.det| ^ Fintype.card ι)⁻¹) *
        (ENNReal.ofReal L ^ (Fintype.card ι * Fintype.card κ) *
          matrixVolume ι κ {X | frob X ≤ 1}) := by
  let _ : Countable (Matrix ι κ ℤ) := inferInstanceAs (Countable (ι → κ → ℤ))
  let _ : MeasurableSingletonClass (Matrix ι κ ℤ) :=
    inferInstanceAs (MeasurableSingletonClass (ι → κ → ℤ))
  exact (blockMeasure_lintegral _ (measurable_matrix_kernel_pair R B C S
    (measurable_frob_ball ι κ L) W)).trans (block_ball hb hc hp hR hS W hL)

end Matrices
