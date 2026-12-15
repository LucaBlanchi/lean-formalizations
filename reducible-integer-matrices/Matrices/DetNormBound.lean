module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section


namespace Matrices
open MeasureTheory Metric Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Comparison of the volumes of the image of the unit ball and the ball
of radius ‖f‖. This works also for a zero-dimensional space. -/
theorem abs_det_le_opNorm (f : E →L[ℝ] E) :
    |LinearMap.det f.toLinearMap| ≤ ‖f‖ ^ finrank ℝ E := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  have hs : f.toLinearMap '' closedBall (0 : E) 1 ⊆ closedBall (0 : E) ‖f‖ := by
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_closedBall_zero_iff] at hx ⊢
    exact (f.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
  have he := measure_mono (μ := μ) hs
  rw [Measure.addHaar_image_linearMap, Measure.addHaar_closedBall' μ 0 (norm_nonneg f),
    ENNReal.mul_le_mul_iff_left (measure_closedBall_pos μ 0 zero_lt_one).ne'
      measure_closedBall_lt_top.ne] at he
  exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg (norm_nonneg _) _)).mp he

theorem equiv_abs_det_bounds (e : E ≃L[ℝ] E) :
    (‖e.symm.toContinuousLinearMap‖ ^ finrank ℝ E)⁻¹ ≤ |LinearMap.det e.toLinearEquiv.toLinearMap| ∧
    |LinearMap.det e.toLinearEquiv.toLinearMap| ≤ ‖e.toContinuousLinearMap‖ ^ finrank ℝ E := by
  refine ⟨?_,abs_det_le_opNorm e.toContinuousLinearMap⟩
  have h := abs_det_le_opNorm e.symm.toContinuousLinearMap
  change |LinearMap.det e.toLinearEquiv.symm.toLinearMap| ≤ _ at h
  rw [LinearEquiv.det_coe_symm, abs_inv] at h
  have hp := abs_pos.mpr e.toLinearEquiv.isUnit_det'.ne_zero
  simpa only [one_div, inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr hp) h

end Matrices
