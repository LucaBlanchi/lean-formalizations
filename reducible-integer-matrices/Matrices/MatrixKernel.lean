module

public import Matrices.IntegralEquiv
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section


/-! Measurability of a single transported block with a variable lower-order shift. -/
namespace Matrices
open scoped ENNReal

variable {ι κ τ Ω : Type*} [MeasurableSpace Ω]

theorem measurable_rect_mul [Fintype κ] {A : Ω → Matrix ι κ ℝ} {D : Ω → Matrix κ τ ℝ}
    (hA : Measurable A) (hD : Measurable D) :
    Measurable (fun x => A x * D x) := by
  apply Measurable.of_eval_matrix
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => (hA.eval_matrix).mul (hD.eval_matrix)

variable [Fintype ι] [Fintype κ] (R B : Matrix ι ι ℝ) (C S : Matrix κ κ ℝ)
    {K : Set (Matrix ι κ ℝ)}

theorem measurable_matrix_kernel (hK : MeasurableSet K)
    {X W : Ω → Matrix ι κ ℝ} {Z : Ω → Matrix ι κ ℤ}
    (hX : Measurable X) (hZ : Measurable Z) (hW : Measurable W) :
    Measurable (fun y => K.indicator (fun _ => (1 : ℝ≥0∞))
      (R * ((Z y).map (Int.cast : ℤ → ℝ) + (X y * C - B * X y) + W y) * S)) := by
  have hmid : Measurable (fun y =>
      (Z y).map (Int.cast : ℤ → ℝ) + (X y * C - B * X y) + W y) := by
    have hu := measurable_rect_mul hX (measurable_const (a := C))
    have hv := measurable_rect_mul (measurable_const (a := B)) hX
    apply Measurable.of_eval_matrix
    intro i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply]
    exact (((measurable_of_countable (Int.cast : ℤ → ℝ)).comp hZ.eval_matrix).add (hu.eval_matrix.sub hv.eval_matrix)).add hW.eval_matrix
  exact (measurable_const.indicator hK).comp
    (measurable_rect_mul (measurable_rect_mul measurable_const hmid) measurable_const)

theorem measurable_matrix_kernel_prod (hK : MeasurableSet K)
    {W : Ω → Matrix ι κ ℝ} (hW : Measurable W) :
    Measurable (fun y : Ω × Matrix ι κ ℝ × Matrix ι κ ℤ =>
      K.indicator (fun _ => (1 : ℝ≥0∞))
        (R * (y.2.2.map (Int.cast : ℤ → ℝ) + (y.2.1 * C - B * y.2.1) + W y.1) * S)) :=
  measurable_matrix_kernel R B C S hK measurable_snd.fst measurable_snd.snd
    (hW.comp measurable_fst)

theorem measurable_matrix_kernel_pair (hK : MeasurableSet K) (W : Matrix ι κ ℝ) :
    Measurable (fun y : Matrix ι κ ℝ × Matrix ι κ ℤ =>
      K.indicator (fun _ => (1 : ℝ≥0∞))
        (R * (y.2.map (Int.cast : ℤ → ℝ) + (y.1 * C - B * y.1) + W) * S)) :=
  measurable_matrix_kernel R B C S hK measurable_fst measurable_snd measurable_const

end Matrices
