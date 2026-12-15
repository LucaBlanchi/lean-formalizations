module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section


namespace Matrices
open MeasureTheory
open scoped ENNReal

variable {E Γ : Type*} [MeasurableSpace E] [Countable Γ]
    {μ : Measure E} {e : Γ → E ≃ᵐ E} {Ω : Set E} {f : E → ℝ≥0∞}

/-- Unfold a sum over disjoint images of the integration region. -/
theorem unfold_translates (he : ∀ i, MeasurePreserving (e i) μ μ)
    (hΩ : MeasurableSet Ω)
    (hd : Pairwise fun i j => Disjoint (e i '' Ω) (e j '' Ω)) (hf : Measurable f) :
    (∫⁻ x in Ω, ∑' i, f (e i x) ∂μ) = ∫⁻ x in ⋃ i, e i '' Ω, f x ∂μ := by
  rw [lintegral_tsum (f := fun i x => f (e i x))
      (fun i => (hf.comp (e i).measurable).aemeasurable),
    lintegral_iUnion (s := fun i => e i '' Ω)
      (fun i => (e i).measurableEmbedding.measurableSet_image' hΩ) hd]
  exact tsum_congr fun i => (he i).setLIntegral_comp_emb (e i).measurableEmbedding f Ω

theorem unfold_translates_le (he : ∀ i, MeasurePreserving (e i) μ μ)
    (hΩ : MeasurableSet Ω)
    (hd : Pairwise fun i j => Disjoint (e i '' Ω) (e j '' Ω)) (hf : Measurable f)
    {D : Set E} (hD : (⋃ i, e i '' Ω) ⊆ D) :
    (∫⁻ x in Ω, ∑' i, f (e i x) ∂μ) ≤ ∫⁻ x in D, f x ∂μ := by
  rw [unfold_translates he hΩ hd hf]
  exact lintegral_mono_set hD

end Matrices
