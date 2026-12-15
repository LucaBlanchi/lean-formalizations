module

public import Matrices.FlagSumIntegral
public import Matrices.FlagBallWeighted
public import Matrices.BlockMeasurable

@[expose] public section


/-! The sum over integral upper blocks averaged over the real shears. -/
namespace Matrices
open MeasureTheory
open scoped ENNReal

variable {r : ℕ} {m : Fin r → ℕ}
    (B R S : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℝ) (L : ℝ)

theorem measurable_flagTransport : Measurable (flagTransport B R S) := by
  refine .of_eval fun i => .of_eval fun j => ?_
  exact measurable_rect_mul (measurable_rect_mul measurable_const
    (measurable_flagConjugate B).eval.eval) measurable_const

theorem measurable_flag_full_ball :
    Measurable (fun x => {A : Matrix (BlockIndex m) (BlockIndex m) ℝ | frob A ≤ L}.indicator
      (fun _ => (1 : ℝ≥0∞)) (flattenBlock (flagTransport B R S x))) :=
  (measurable_const.indicator (measurable_frob_ball _ _ L)).comp
    (measurable_flattenBlock.comp (measurable_flagTransport B R S))

variable {B R S L}

theorem flag_count_integral
    (hb : ∀ i, B i ∈ integralBlock (Fin (m i)) (Fin (m i)))
    (hp : ∀ i j, i < j → IsCoprime (B i).charpoly (B j).charpoly)
    (hR : ∀ i, (R i).det ≠ 0) (hS : ∀ i, (S i).det ≠ 0) (hL : 0 < L) :
    (∫⁻ x, ∑' z : ∀ a, UpperEntries m ℤ a,
      {A : Matrix (BlockIndex m) (BlockIndex m) ℝ | frob A ≤ L}.indicator
        (fun _ => (1 : ℝ≥0∞)) (flattenBlock (flagTransport B R S (fun a => (x a, z a))))
      ∂Measure.pi (flagCubeMeasure m)) *
      (∏ a : UpperPair r, ENNReal.ofReal (|(R a.val.1).det| ^ m a.val.2 *
        |(S a.val.2).det| ^ m a.val.1)) ≤
    ENNReal.ofReal L ^ (∑ a : UpperPair r, m a.val.1 * m a.val.2) *
      ∏ a : UpperPair r, matrixVolume (Fin (m a.val.1)) (Fin (m a.val.2)) {X | frob X ≤ 1} := by
  rw [← flag_sum_integral m (measurable_flag_full_ball B R S L)]
  exact flag_ball_weighted hb hp hR hS hL

end Matrices
