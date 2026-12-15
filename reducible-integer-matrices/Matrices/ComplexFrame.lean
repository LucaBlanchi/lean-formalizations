module

public import Matrices.ComplexChartMinor
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section

namespace Matrices
open Matrix

/-- The complex frame extracted from an invertible real matrix has a left inverse. -/
theorem real_complex_frame_left_inverse {a : ℕ}
    (G H : Matrix (Fin a ⊕ Fin a) (Fin a ⊕ Fin a) ℝ) (h : H * G = 1) :
    let C := G.map (algebraMap ℝ ℂ) *
      fromRows (1 : Matrix (Fin a) (Fin a) ℂ) (-Complex.I • 1)
    let P := fromCols (1 : Matrix (Fin a) (Fin a) ℂ) 0 * H.map (algebraMap ℝ ℂ)
    P * C = 1 := by
  dsimp
  have hm : H.map (algebraMap ℝ ℂ) * G.map (algebraMap ℝ ℂ) = 1 := by
    rw [← Matrix.map_mul]
    rw [h]
    simp
  simp only [Complex.coe_algebraMap] at hm
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (H.map Complex.ofReal), hm, Matrix.one_mul]
  simp [fromCols_mul_fromRows]

end Matrices

namespace Matrices
open Matrix

/-- Every invertible real matrix admits a uniformly bounded normalized complex row chart. -/
theorem bounded_complex_frame_chart {a : ℕ}
    (G H : Matrix (Fin a ⊕ Fin a) (Fin a ⊕ Fin a) ℝ) (h : H * G = 1) :
    let C := G.map (algebraMap ℝ ℂ) *
      fromRows (1 : Matrix (Fin a) (Fin a) ℂ) (-Complex.I • 1)
    ∃ f : Fin a → (Fin a ⊕ Fin a), Function.Injective f ∧
      (C.submatrix f id).det ≠ 0 ∧
      ∀ j i, ‖(C j ᵥ* (C.submatrix f id)⁻¹) i‖ ≤ 1 := by
  dsimp
  let C := G.map (algebraMap ℝ ℂ) *
    fromRows (1 : Matrix (Fin a) (Fin a) ℂ) (-Complex.I • 1)
  let P := fromCols (1 : Matrix (Fin a) (Fin a) ℂ) 0 * H.map (algebraMap ℝ ℂ)
  have he : P*C=1 := real_complex_frame_left_inverse G H h
  obtain ⟨f,hf,hb⟩ := bounded_row_chart_of_left_inverse C P he
  exact ⟨f,row_minor_injective C hf,hf,hb⟩

end Matrices
