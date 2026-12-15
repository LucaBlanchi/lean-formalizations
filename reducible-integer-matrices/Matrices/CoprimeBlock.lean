module

public import Matrices.SylvesterAverage
public import Matrices.MatrixCube
public import Matrices.MatrixMeasure
public import Matrices.IntegralEquiv

@[expose] public section


namespace Matrices
open MeasureTheory
open scoped ENNReal

theorem coprime_block {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {B R : Matrix ι ι ℝ} {C S : Matrix κ κ ℝ}
    (hb : B ∈ integralBlock ι ι) (hc : C ∈ integralBlock κ κ)
    (hp : IsCoprime B.charpoly C.charpoly)
    (hR : R.det ≠ 0) (hS : S.det ≠ 0)
    (W : Matrix ι κ ℝ) {K : Set (Matrix ι κ ℝ)} (hK : MeasurableSet K) :
    (∫⁻ X in matrixCube ι κ, ∑' Z : Matrix ι κ ℤ, K.indicator (fun _ => (1 : ℝ≥0∞))
      (R * (Z.map (Int.cast : ℤ → ℝ) + (X * C - B * X) + W) * S) ∂matrixVolume ι κ) =
      ENNReal.ofReal ((|R.det| ^ Fintype.card κ * |S.det| ^ Fintype.card ι)⁻¹) *
        matrixVolume ι κ K := by
  have : SFinite (matrixVolume ι κ) := inferInstanceAs (SFinite (volume : Measure (ι → κ → ℝ)))
  have hs := exactCell_fundamental (matrixCube_exact ι κ)
    (matrixCube_measurable ι κ) (matrixVolume ι κ)
  refine Eq.trans ?_ (sylvester_average _ hs (matrixVolume_unit_cube ι κ) hb hc hp hR hS W hK)
  apply lintegral_congr
  intro X
  exact (tsum_integralBlock (fun Z => K.indicator (fun _ => (1 : ℝ≥0∞))
    (R * (Z + sylvester B C X + W) * S))).symm
end Matrices
