module

public import Matrices.OrbitSection
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section

namespace Matrices
open Set MeasureTheory
open scoped ENNReal
noncomputable section

variable {G X : Type*} [Group G] [Countable G] [MulAction G X]
    [MeasurableSpace X] [MeasurableConstSMul G X] {μ : Measure X}
    [SMulInvariantMeasure G X μ]

 theorem fundamental_periodization {D : Set X} (hD : IsFundamentalDomain G D μ)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in D, ∑' g : G, f (g • x) ∂μ = ∫⁻ x, f x ∂μ := by
  rw [lintegral_tsum (μ := μ.restrict D) (f := fun g x => f (g • x))
    (fun g => (hf.comp (measurable_const_smul g)).aemeasurable)]
  exact (hD.lintegral_eq_tsum'' f).symm

 theorem invariant_fundamental_integral {D E : Set X}
    (hD : IsFundamentalDomain G D μ) (hE : IsFundamentalDomain G E μ)
    (f : X → ℝ≥0∞) (hf : ∀ (g : G) (x : X), f (g • x) = f x) :
    ∫⁻ x in D, f x ∂μ = ∫⁻ x in E, f x ∂μ :=
  hD.setLIntegral_eq hE f hf

 theorem fundamental_counting_bound {D : Set X} (hD : IsFundamentalDomain G D μ)
    {f : X → ℝ≥0∞} (hf : Measurable f) {B : ℝ≥0∞}
    (h : ∀ᵐ x ∂μ.restrict D, ∑' g : G, f (g • x) ≤ B) :
    ∫⁻ x, f x ∂μ ≤ B * μ D := by
  rw [← fundamental_periodization hD hf]
  calc
    ∫⁻ x in D, ∑' g : G, f (g • x) ∂μ ≤ ∫⁻ _ in D, B ∂μ := lintegral_mono_ae h
    _ = B * μ D := by simp

end
end Matrices
