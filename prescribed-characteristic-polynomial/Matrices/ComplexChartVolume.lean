module

public import Matrices.ComplexOrbitChart
public import Matrices.MatrixMeasure
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

namespace Matrices
open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise
noncomputable section

/-- The box used after inversion of the chart coordinate. -/
def chartBox (a : ℕ) (R : ℝ) : Set (Matrix (Fin a) (Fin a) ℝ) :=
  {X | ∀ i j, |X i j| ≤ R}

theorem chartBox_volume (a : ℕ) {R : ℝ} :
    matrixVolume (Fin a) (Fin a) (chartBox a R) = ENNReal.ofReal (2*R)^(a*a) := by
  have he : chartBox a R = {X | ∀ i j, X i j ∈ Set.Icc (-R) R} := by
    ext X
    simp [chartBox, abs_le]
  rw [he, matrixVolume_box]
  simp [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, pow_mul]

/-- An upper bound for the physical test in flat (X,Y⁻¹) coordinates.
The identification of this product measure with quotient Haar is a separate lemma. -/
theorem complex_chart_test_volume (a : ℕ) {α β T : ℝ} (hβ : β ≠ 0) (_hT : 0 ≤ T) :
    ((matrixVolume (Fin a) (Fin a)).prod (matrixVolume (Fin a) (Fin a)))
      {p | p.1 ∈ chartBox a 1 ∧
        frob (α • (1 : Matrix (Fin a ⊕ Fin a) (Fin a ⊕ Fin a) ℝ) +
          β • fromBlocks (p.2 * p.1) (-p.2)
            (p.2⁻¹ + p.1 * p.2 * p.1) (-p.1 * p.2)) ≤ T} ≤
      ENNReal.ofReal 2^(a*a) * ENNReal.ofReal (2*(T/|β|))^(a*a) := by
  let : SFinite (matrixVolume (Fin a) (Fin a)) := by
    change SFinite (Measure.pi (fun _ : Fin a => Measure.pi (fun _ : Fin a => (volume : Measure ℝ))))
    infer_instance
  have hs : {p : Matrix (Fin a) (Fin a) ℝ × Matrix (Fin a) (Fin a) ℝ |
      p.1 ∈ chartBox a 1 ∧ frob (α • (1 : Matrix (Fin a ⊕ Fin a) (Fin a ⊕ Fin a) ℝ) +
        β • fromBlocks (p.2 * p.1) (-p.2)
          (p.2⁻¹ + p.1 * p.2 * p.1) (-p.1 * p.2)) ≤ T} ⊆
      chartBox a 1 ×ˢ chartBox a (T/|β|) := by
    intro p hp
    exact ⟨hp.1, complex_orbit_inverse_bound p.1 p.2⁻¹ p.2 hβ hp.2⟩
  refine (measure_mono hs).trans_eq ?_
  rw [Measure.prod_prod,chartBox_volume a,chartBox_volume a]
  norm_num

end
end Matrices
