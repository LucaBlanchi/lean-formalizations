module

public import Matrices.FlagAverage
public import Matrices.FlagFrob

@[expose] public section


namespace Matrices
open MeasureTheory
open scoped ENNReal
variable {r : ℕ} {m : Fin r → ℕ}
    (B R S : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℝ) (L : ℝ)

noncomputable def flagTransport (x : FlagVariables m) : BlockMat m ℝ :=
  fun i j => R i * flagConjugate B x i j * S j

theorem flag_ball_indicator_le (x : FlagVariables m) :
    {A : Matrix (BlockIndex m) (BlockIndex m) ℝ | frob A ≤ L}.indicator
      (fun _ => (1 : ℝ≥0∞)) (flattenBlock (flagTransport B R S x)) ≤
      ∏ a, flagBallIndicator B R S L a x := by
  by_cases h : frob (flattenBlock (flagTransport B R S x)) ≤ L
  · rw [Set.indicator_of_mem (show flattenBlock (flagTransport B R S x) ∈ {A | frob A ≤ L} from h)]
    have he (a : UpperPair r) : flagBallIndicator B R S L a x = 1 := by
      apply Set.indicator_of_mem
      exact (frob_block_le (flagTransport B R S x) a.val.1 a.val.2).trans h
    simp only [he, Finset.prod_const_one]
    exact le_rfl
  · rw [Set.indicator_of_notMem (show flattenBlock (flagTransport B R S x) ∉ {A | frob A ≤ L} from h)]
    exact bot_le

theorem flag_ball_upper
    (hb : ∀ i, B i ∈ integralBlock (Fin (m i)) (Fin (m i)))
    (hp : ∀ i j, i < j → IsCoprime (B i).charpoly (B j).charpoly)
    (hR : ∀ i, (R i).det ≠ 0) (hS : ∀ i, (S i).det ≠ 0) (hL : 0 < L) :
    (∫⁻ x, {A : Matrix (BlockIndex m) (BlockIndex m) ℝ | frob A ≤ L}.indicator
      (fun _ => (1 : ℝ≥0∞)) (flattenBlock (flagTransport B R S x))
      ∂Measure.pi (flagBlockMeasure m)) ≤ ∏ a, flagBallMass R S L a := by
  rw [← flag_average hb hp hR hS hL]
  exact lintegral_mono (flag_ball_indicator_le B R S L)
end Matrices
