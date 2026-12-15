module

public import Matrices.TriangularAverage
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

@[expose] public section


namespace Matrices
open MeasureTheory Function
open scoped ENNReal

/-- The block variables include both the real shear and the integral entry. -/
theorem mixed_triangular {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Z : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Z i)]
    [∀ i, Countable (Z i)] [∀ i, MeasurableSingletonClass (Z i)]
    [∀ i, Nonempty (X i)] [∀ i, Nonempty (Z i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] (level : ι → ℕ)
    {g : ι → (∀ i, X i × Z i) → ℝ≥0∞} {C : ι → ℝ≥0∞}
    (hg : ∀ i, Measurable (g i))
    (ht : ∀ i j, j ≠ i → level j ≤ level i → ∀ x y, g j (update x i y) = g j x)
    (hC : ∀ i x, (∫⁻ y, ∑' z, g i (update x i (y,z)) ∂μ i) = C i) :
    (∫⁻ z, ∏ i, g i z ∂Measure.pi (fun i => (μ i).prod Measure.count)) = ∏ i, C i := by
  apply triangular_average _ level hg ht
  intro i x
  have hm : Measurable (fun y : X i × Z i => g i (update x i y)) :=
    (hg i).comp (measurable_update x (a := i))
  rw [lintegral_prod _ hm.aemeasurable]
  simp_rw [lintegral_count]
  exact hC i x
end Matrices
