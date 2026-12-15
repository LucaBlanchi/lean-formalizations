module

public import Matrices.CoprimeBlock
public import Matrices.FrobVolume

@[expose] public section


namespace Matrices
open MeasureTheory
open scoped ENNReal

/-- §3. Averaging one rectangular block with arbitrary fixed shift.
S denotes the inverse of the right diagonal block in the paper. -/
theorem block_ball {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {B R : Matrix ι ι ℝ} {C S : Matrix κ κ ℝ}
    (hb : B ∈ integralBlock ι ι) (hc : C ∈ integralBlock κ κ)
    (hp : IsCoprime B.charpoly C.charpoly)
    (hR : R.det ≠ 0) (hS : S.det ≠ 0)
    (W : Matrix ι κ ℝ) {L : ℝ} (hL : 0 < L) :
    (∫⁻ X in matrixCube ι κ, ∑' Z : Matrix ι κ ℤ,
      {A : Matrix ι κ ℝ | frob A ≤ L}.indicator (fun _ => (1 : ℝ≥0∞))
        (R * (Z.map (Int.cast : ℤ → ℝ) + (X * C - B * X) + W) * S) ∂matrixVolume ι κ) =
      ENNReal.ofReal ((|R.det| ^ Fintype.card κ * |S.det| ^ Fintype.card ι)⁻¹) *
        (ENNReal.ofReal L ^ (Fintype.card ι * Fintype.card κ) *
          matrixVolume ι κ {X | frob X ≤ 1}) := by
  rw [coprime_block hb hc hp hR hS W (measurable_frob_ball ι κ L), frob_volume ι κ hL]
end Matrices
