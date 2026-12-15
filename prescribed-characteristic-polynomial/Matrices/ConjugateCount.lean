module

public import Matrices.ConjugateOrthogonal
public import Matrices.BlockMeasurable
public import Matrices.FrobVolume
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section


namespace Matrices
open Matrix
open scoped ENNReal

variable {ι K : Type*} [Fintype ι] [DecidableEq ι]
    (M : K → Matrix ι ι ℝ) (L : ℝ)

/-- Count the indices whose transported matrix lies in the Frobenius ball. -/
noncomputable def conjugateCount (h : Matrix ι ι ℝ) : ℝ≥0∞ :=
  ∑' k, {X : Matrix ι ι ℝ | frob X ≤ L}.indicator
    (fun _ => (1 : ℝ≥0∞)) (h * M k * h⁻¹)

theorem measurable_conjugateCount [Countable K] : Measurable (conjugateCount M L) := by
  unfold conjugateCount
  apply Measurable.tsum
  intro k
  exact (measurable_const.indicator (measurable_frob_ball ι ι L)).comp
    (measurable_rect_mul (measurable_rect_mul measurable_id measurable_const)
      measurable_matrix_inverse)

theorem conjugateCount_left_orthogonal (h : Matrix ι ι ℝ)
    {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) :
    conjugateCount M L (U * h) = conjugateCount M L h := by
  apply tsum_congr
  intro k
  simp only [Set.indicator, Set.mem_ofPred, conjugate_frob_left_orthogonal h (M k) hU]

end Matrices
