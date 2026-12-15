module

public import Matrices.UnfoldTranslates

@[expose] public section


namespace Matrices
open MeasureTheory
open scoped ENNReal

theorem incidence_average {E Γ : Type*} [MeasurableSpace E] [Countable Γ]
    {μ : Measure E} {e : Γ → E ≃ᵐ E} {Ω D : Set E} {f : E → ℝ≥0∞}
    (he : ∀ i, MeasurePreserving (e i) μ μ) (hΩ : MeasurableSet Ω)
    (hd : Pairwise fun i j => Disjoint (e i '' Ω) (e j '' Ω))
    (hD : MeasurableSet D) (hf : Measurable f) {c : ℝ≥0∞}
    (hc : ∀ x ∈ Ω, c ≤ ∑' i, D.indicator f (e i x)) :
    c * μ Ω ≤ ∫⁻ y in D, f y ∂μ := by
  calc
    _ = ∫⁻ x in Ω, c ∂μ := by simp
    _ ≤ ∫⁻ x in Ω, ∑' i, D.indicator f (e i x) ∂μ := setLIntegral_mono' hΩ hc
    _ = ∫⁻ x in ⋃ i, e i '' Ω, D.indicator f x ∂μ :=
      unfold_translates he hΩ hd (hf.indicator hD)
    _ ≤ ∫⁻ x, D.indicator f x ∂μ := by simpa using (lintegral_mono_set (f := D.indicator f) (μ := μ) (Set.subset_univ (⋃ i, e i '' Ω)))
    _ = _ := lintegral_indicator hD f
end Matrices
