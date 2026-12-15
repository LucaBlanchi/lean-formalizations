module

public import Matrices.IntegralFiber
public import Matrices.SliceShift
public import Matrices.BallScale

@[expose] public section


open MeasureTheory Metric Module
open scoped ENNReal
namespace Matrices

/-- Lemma 3 before substitution of the two fundamental volumes. The
index z is any integral lift and the cutoff uses its quotient norm. -/
theorem rational_slice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {P : Submodule ℝ E}
    {μ : Measure E} {ν : Measure P} [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    {Γ : AddSubgroup E} [Countable Γ]
    {s : Set E} {t : Set P} (hs : IsAddFundamentalDomain Γ s μ)
    (ht : IsAddFundamentalDomain (sectionGroup Γ P) t ν)
    (F : E →+ P) (hF : Measurable F) (hsur : Function.Surjective F)
    (hL : ∀ a ∈ Γ, (F a : E) ∈ Γ) {z : E} (hz : z ∈ Γ) {R : ℝ} (hR : 0 ≤ R) :
    ν t * (∫⁻ x in s, ∑' a : {x : Γ // x.val - z ∈ P},
      (closedBall (0 : E) R).indicator (fun _ => (1 : ℝ≥0∞)) (a.val.val + (F x : E)) ∂μ) ≤
    μ s * (if ‖z - (P.orthogonalProjectionOnto z : E)‖ ≤ R then
      ENNReal.ofReal R ^ finrank ℝ P * ν (closedBall (0 : P) 1) else 0) := by
  have hf : Measurable ((closedBall (0 : E) R).indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator measurableSet_closedBall
  rw [integral_fiber hs ht F hF hsur hL hz hf, ← haar_ball_scale ν hR]
  exact mul_le_mul_of_nonneg_left (slice_bound_shift ν z R) bot_le
end Matrices
