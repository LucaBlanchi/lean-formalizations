module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section


open MeasureTheory Metric Module

namespace Matrices

/-- Homogeneity for the closed unit ball, including a zero-dimensional slice. -/
theorem haar_ball_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {R : ℝ} (hR : 0 ≤ R) :
    μ (closedBall (0 : E) R) = ENNReal.ofReal R ^ finrank ℝ E * μ (closedBall (0 : E) 1) := by
  rw [Measure.addHaar_closedBall' μ 0 hR, ENNReal.ofReal_pow hR]

theorem ball_scale (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {R : ℝ} (hR : 0 < R) :
    volume (closedBall (0 : E) R) =
      ENNReal.ofReal R ^ finrank ℝ E * volume (closedBall (0 : E) 1) :=
  haar_ball_scale volume hR.le

end Matrices
