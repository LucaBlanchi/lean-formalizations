module

public import Matrices.FiberAverage
public import Matrices.SliceBound

@[expose] public section


open MeasureTheory Metric
open scoped ENNReal
namespace Matrices

theorem fiber_slice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Submodule ℝ E}
    {μ : Measure E} {ν : Measure P} [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    [SFinite μ] [SFinite ν]
    {Γ : AddSubgroup E} {L : AddSubgroup P} [Countable Γ] [Countable L]
    {s : Set E} {t : Set P} (hs : IsAddFundamentalDomain Γ s μ)
    (ht : IsAddFundamentalDomain L t ν) (F : E →+ P) (hF : Measurable F)
    (hsur : Function.Surjective F) (hL : ∀ a ∈ Γ, F a ∈ L)
    {z : E} (hz : ∀ u : P, inner ℝ z (u : E) = 0) (R : ℝ) :
    ν t * (∫⁻ x in s, ∑' a : L, (closedBall (0 : E) R).indicator
      (fun _ => (1 : ℝ≥0∞)) (z + ((a.val + F x : P) : E)) ∂μ) ≤
      μ s * (if ‖z‖ ≤ R then ν (closedBall (0 : P) R) else 0) := by
  let f (u : P) := (closedBall (0 : E) R).indicator (fun _ => (1 : ℝ≥0∞)) (z + (u : E))
  have hf : Measurable f := (measurable_const.indicator measurableSet_closedBall).comp
    (measurable_const.add continuous_subtype_val.measurable)
  exact (fiber_average hs ht F hF hsur hL hf).le.trans
    (mul_le_mul_of_nonneg_left (slice_bound ν hz R) (bot_le))
end Matrices
