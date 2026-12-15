module

public import Matrices.BlockBall

@[expose] public section


namespace Matrices
open MeasureTheory
open scoped ENNReal

theorem block_cancellation {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {B R : Matrix ι ι ℝ} {C S : Matrix κ κ ℝ}
    (hb : B ∈ integralBlock ι ι) (hc : C ∈ integralBlock κ κ)
    (hp : IsCoprime B.charpoly C.charpoly) (hR : R.det ≠ 0) (hS : S.det ≠ 0)
    (W : Matrix ι κ ℝ) {L : ℝ} (hL : 0 < L) :
    ENNReal.ofReal (|R.det| ^ Fintype.card κ * |S.det| ^ Fintype.card ι) *
    (∫⁻ X in matrixCube ι κ, ∑' Z : Matrix ι κ ℤ,
      {A : Matrix ι κ ℝ | frob A ≤ L}.indicator (fun _ => (1 : ℝ≥0∞))
        (R * (Z.map (Int.cast : ℤ → ℝ) + (X * C - B * X) + W) * S) ∂matrixVolume ι κ) =
    ENNReal.ofReal L ^ (Fintype.card ι * Fintype.card κ) *
      matrixVolume ι κ {X | frob X ≤ 1} := by
  have hd : 0 < |R.det| ^ Fintype.card κ * |S.det| ^ Fintype.card ι :=
    mul_pos (pow_pos (abs_pos.mpr hR) _) (pow_pos (abs_pos.mpr hS) _)
  rw [block_ball hb hc hp hR hS W hL, ← mul_assoc, ← ENNReal.ofReal_mul hd.le,
    mul_inv_cancel₀ hd.ne', ENNReal.ofReal_one, one_mul]
end Matrices
