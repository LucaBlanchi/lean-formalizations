module

public import Matrices.FibreIntegralProduct

@[expose] public section
namespace Matrices
open MeasureTheory
open scoped ENNReal
noncomputable section
variable {X₁ X₂ Y₁ Y₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (μ₁ : Measure X₁) (μ₂ : Measure X₂) (ν₁ : Measure Y₁) (ν₂ : Measure Y₂)
    [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂]
    {S₁ R₁ : Set X₁} {S₂ R₂ : Set X₂} {a₁ : X₁ → Y₁ → X₁} {a₂ : X₂ → Y₂ → X₂}
    {D₁ D₂ A₁ A₂ : ℝ≥0∞}
omit [SFinite ν₁] in
theorem FibreIntegralBound.prod
    (h₁ : FibreIntegralBound μ₁ ν₁ S₁ R₁ a₁ D₁ A₁)
    (h₂ : FibreIntegralBound μ₂ ν₂ S₂ R₂ a₂ D₂ A₂)
    (ha₁ : ∀ x,Measurable (a₁ x)) (ha₂ : ∀ x,Measurable (a₂ x)) :
    FibreIntegralBound (μ₁.prod μ₂) (ν₁.prod ν₂) (S₁ ×ˢ S₂) (R₁ ×ˢ R₂)
      (fun x y => (a₁ x.1 y.1,a₂ x.2 y.2)) (D₁*D₂) (A₁*A₂) := by
  intro f C hf hs hc
  rw [lintegral_prod f hf.aemeasurable]
  apply fibre_integral_two μ₁ μ₂ ν₁ ν₂ h₁ h₂ ha₂ (f:=fun x y => f (x,y)) hf
  · intro x y h
    exact hs (x,y) h
  · intro x hx y hy
    have hm : Measurable (fun z : Y₁ × Y₂ => f (a₁ x z.1,a₂ y z.2)) :=
      hf.comp (((ha₁ x).comp measurable_fst).prodMk ((ha₂ y).comp measurable_snd))
    rw [←lintegral_prod _ hm.aemeasurable]
    exact hc (x,y) ⟨hx,hy⟩
end
end Matrices
