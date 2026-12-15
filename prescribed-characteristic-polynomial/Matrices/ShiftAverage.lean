module

public import Matrices.FiberAverage
public import Mathlib.MeasureTheory.Group.LIntegral

@[expose] public section


open MeasureTheory
open scoped ENNReal
namespace Matrices

/-- The coprime case in §3. The lower-separation blocks can contribute
an arbitrary translation, even when it is not integral. -/
theorem shifted_average {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [μ.IsAddHaarMeasure] [SFinite μ]
    {Γ : AddSubgroup E} [Countable Γ]
    {s : Set E} (hs : IsAddFundamentalDomain Γ s μ) (h0 : μ s ≠ 0) (ht : μ s ≠ ⊤)
    (F : E →+ E) (hF : Measurable F) (hsur : Function.Surjective F)
    (hL : ∀ a ∈ Γ, F a ∈ Γ) {f : E → ℝ≥0∞} (hf : Measurable f) (w : E) :
    (∫⁻ x in s, ∑' a : Γ, f ((a : E) + F x + w) ∂μ) = ∫⁻ y, f y ∂μ := by
  have hw : Measurable (fun x => f (w+x)) := hf.comp (measurable_const.add measurable_id)
  have he := fiber_average hs hs F hF hsur hL hw
  rw [lintegral_add_left_eq_self] at he
  have h := (ENNReal.mul_right_inj h0 ht).mp he
  simpa only [periodize, add_comm w] using h
end Matrices
