module

public import Matrices.FlagConjugation
public import Matrices.FrobBlocks
public import Matrices.BlockBall

@[expose] public section


namespace Matrices
open Matrix MeasureTheory
open scoped ENNReal

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {B R : Matrix ι ι ℝ} {C S : Matrix κ κ ℝ}

noncomputable def frobIndicator {α β : Type*} [Fintype α] [Fintype β]
    (L : ℝ) (A : Matrix α β ℝ) : ℝ≥0∞ :=
  {X : Matrix α β ℝ | frob X ≤ L}.indicator (fun _ => 1) A

/-- Average the integral upper block while retaining both diagonal restrictions. -/
theorem two_block_average_bound
    (hb : B ∈ integralBlock ι ι) (hc : C ∈ integralBlock κ κ)
    (hp : IsCoprime B.charpoly C.charpoly)
    (hR : R.det ≠ 0) (hS : S.det ≠ 0) {L : ℝ} (hL : 0 < L) :
    (∫⁻ X in matrixCube ι κ, ∑' Z : Matrix ι κ ℤ, frobIndicator L
      (fromBlocks R (R * X) 0 S * fromBlocks B (Z.map (Int.cast : ℤ → ℝ)) 0 C *
       (fromBlocks R (R * X) 0 S)⁻¹) ∂matrixVolume ι κ) ≤
    frobIndicator L (R * B * R⁻¹) * frobIndicator L (S * C * S⁻¹) *
      (ENNReal.ofReal ((|R.det| ^ Fintype.card κ / |S.det| ^ Fintype.card ι)⁻¹) *
        (ENNReal.ofReal L ^ (Fintype.card ι * Fintype.card κ) *
          matrixVolume ι κ {X | frob X ≤ 1})) := by
  have hsi : S⁻¹.det ≠ 0 := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero hS
  have hball := block_ball hb hc hp hR hsi 0 hL
  rw [det_nonsing_inv, Ring.inverse_eq_inv, abs_inv, inv_pow, ← div_eq_mul_inv] at hball
  let D := frobIndicator L (R * B * R⁻¹) * frobIndicator L (S * C * S⁻¹)
  have hfin : D ≠ ⊤ := by
    unfold D frobIndicator
    simp only [Set.indicator]
    split_ifs <;> simp
  rw [← hball, ← lintegral_const_mul' _ _ hfin]
  apply lintegral_mono
  intro X
  dsimp only [D]
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro Z
  rw [Matrix.inv_eq_right_inv (flag_right_inverse (R.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hR))
    (S.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hS)) X), flag_conjugation, add_zero, add_sub_assoc]
  unfold frobIndicator
  by_cases hh : frob (fromBlocks (R * B * R⁻¹)
      (R * (Z.map (Int.cast : ℤ → ℝ) + (X * C - B * X)) * S⁻¹) 0 (S * C * S⁻¹)) ≤ L
  · simp [Set.indicator, hh, (frob_le_fromBlocks₁₁ _ _ _ _).trans hh,
      (frob_le_fromBlocks₂₂ _ _ _ _).trans hh, (frob_le_fromBlocks₁₂ _ _ _ _).trans hh]
  · simp [Set.indicator, hh]

end Matrices
