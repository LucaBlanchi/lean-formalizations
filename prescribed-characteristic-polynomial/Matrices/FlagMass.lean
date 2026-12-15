module

public import Matrices.FlagAverage

@[expose] public section


/-! Cancellation of the cross-block Jacobian against the integrated ball factors. -/
namespace Matrices
open MeasureTheory
open scoped ENNReal

variable {r : ℕ} {m : Fin r → ℕ}
    {B R S : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℝ} {L : ℝ}

theorem flag_mass (hR : ∀ i, (R i).det ≠ 0) (hS : ∀ i, (S i).det ≠ 0) (L : ℝ) :
    (∏ a, flagBallMass R S L a) *
      (∏ a : UpperPair r, ENNReal.ofReal (|(R a.val.1).det| ^ m a.val.2 *
        |(S a.val.2).det| ^ m a.val.1)) =
    ENNReal.ofReal L ^ (∑ a : UpperPair r, m a.val.1 * m a.val.2) *
      ∏ a : UpperPair r, matrixVolume (Fin (m a.val.1)) (Fin (m a.val.2)) {X | frob X ≤ 1} := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  have hp := mul_pos (pow_pos (abs_pos.mpr (hR a.val.1)) (m a.val.2))
    (pow_pos (abs_pos.mpr (hS a.val.2)) (m a.val.1))
  rw [flagBallMass, mul_right_comm, ← ENNReal.ofReal_mul (inv_pos.mpr hp).le,
    inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one, one_mul]

theorem flag_average_mass
    (hb : ∀ i, B i ∈ integralBlock (Fin (m i)) (Fin (m i)))
    (hp : ∀ i j, i < j → IsCoprime (B i).charpoly (B j).charpoly)
    (hR : ∀ i, (R i).det ≠ 0) (hS : ∀ i, (S i).det ≠ 0) (hL : 0 < L) :
    (∫⁻ x, ∏ a, flagBallIndicator B R S L a x ∂Measure.pi (flagBlockMeasure m)) *
      (∏ a : UpperPair r, ENNReal.ofReal (|(R a.val.1).det| ^ m a.val.2 *
        |(S a.val.2).det| ^ m a.val.1)) =
    ENNReal.ofReal L ^ (∑ a : UpperPair r, m a.val.1 * m a.val.2) *
      ∏ a : UpperPair r, matrixVolume (Fin (m a.val.1)) (Fin (m a.val.2)) {X | frob X ≤ 1} := by
  rw [flag_average hb hp hR hS hL, flag_mass hR hS]

end Matrices
