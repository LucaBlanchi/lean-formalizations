module

public import Matrices.FlagMeasurable
public import Matrices.BlockKernelAverage
public import Matrices.TriangularAverage

@[expose] public section


/-! Simultaneous averaging over all upper blocks of a flag (§3). -/
namespace Matrices
open MeasureTheory
open scoped ENNReal

variable {r : ℕ}

noncomputable def flagBlockMeasure (m : Fin r → ℕ) (a : UpperPair r) : Measure (FlagBlock m a) :=
  let ι := Fin (m a.val.1)
  let κ := Fin (m a.val.2)
  blockMeasure ((matrixVolume ι κ).restrict (matrixCube ι κ)) (Matrix ι κ ℤ)

instance flagBlockMeasure_sigmaFinite (m : Fin r → ℕ) (a : UpperPair r) :
    SigmaFinite (flagBlockMeasure m a) := by
  let ι := Fin (m a.val.1)
  let κ := Fin (m a.val.2)
  let _ : Countable (Matrix ι κ ℤ) := inferInstanceAs (Countable (ι → κ → ℤ))
  let _ : MeasurableSingletonClass (Matrix ι κ ℤ) :=
    inferInstanceAs (MeasurableSingletonClass (ι → κ → ℤ))
  let _ : IsFiniteMeasure ((matrixVolume ι κ).restrict (matrixCube ι κ)) := by
    constructor
    rw [Measure.restrict_apply_univ, matrixCube, matrixVolume_unit_cube]
    exact ENNReal.one_lt_top
  exact blockMeasure_sigmaFinite ((matrixVolume ι κ).restrict (matrixCube ι κ))

variable {m : Fin r → ℕ} (B R S : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℝ) (L : ℝ)

noncomputable def flagBallIndicator (a : UpperPair r) (x : FlagVariables m) : ℝ≥0∞ :=
  {A : Matrix (Fin (m a.val.1)) (Fin (m a.val.2)) ℝ | frob A ≤ L}.indicator
    (fun _ => (1 : ℝ≥0∞))
    (R a.val.1 * flagConjugate B x a.val.1 a.val.2 * S a.val.2)

noncomputable def flagBallMass (a : UpperPair r) : ℝ≥0∞ :=
  ENNReal.ofReal ((|(R a.val.1).det| ^ m a.val.2 * |(S a.val.2).det| ^ m a.val.1)⁻¹) *
    (ENNReal.ofReal L ^ (m a.val.1 * m a.val.2) *
      matrixVolume (Fin (m a.val.1)) (Fin (m a.val.2)) {X | frob X ≤ 1})

theorem measurable_flagBallIndicator (a : UpperPair r) :
    Measurable (flagBallIndicator B R S L a) :=
  (measurable_const.indicator (measurable_frob_ball _ _ L)).comp
    (measurable_rect_mul (measurable_rect_mul measurable_const
      (measurable_flagConjugate B).eval.eval) measurable_const)

theorem flagBallIndicator_update (a j : UpperPair r) (hne : j ≠ a)
    (hle : separation j ≤ separation a) (x : FlagVariables m) (y : FlagBlock m a) :
    flagBallIndicator B R S L j (Function.update x a y) = flagBallIndicator B R S L j x := by
  unfold flagBallIndicator
  rw [flagConjugate_upper B _ j, flagConjugate_upper B x j, flagShift_update B x a y j hle,
    Function.update_of_ne hne]

variable {B R S L}

/-- Integration in decreasing separation eliminates the mixed terms. -/
theorem flag_average
    (hb : ∀ i, B i ∈ integralBlock (Fin (m i)) (Fin (m i)))
    (hp : ∀ i j, i < j → IsCoprime (B i).charpoly (B j).charpoly)
    (hR : ∀ i, (R i).det ≠ 0) (hS : ∀ i, (S i).det ≠ 0) (hL : 0 < L) :
    (∫⁻ x, ∏ a, flagBallIndicator B R S L a x ∂Measure.pi (flagBlockMeasure m)) =
      ∏ a, flagBallMass R S L a := by
  refine triangular_average (flagBlockMeasure m) separation
    (measurable_flagBallIndicator B R S L) (flagBallIndicator_update B R S L) ?_
  intro a x
  simp only [flagBallIndicator, flagConjugate_upper B _ a, flagShift_update B x a _ a le_rfl,
    Function.update_self]
  simpa only [Fintype.card_fin, flagBallMass] using!
    block_kernel_average (hb a.val.1) (hb a.val.2) (hp _ _ a.property)
      (hR a.val.1) (hS a.val.2) (flagShift B x a) hL

end Matrices
