module

public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
namespace Matrices
open MeasureTheory
open scoped ENNReal
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
def FibreIntegralBound (μ : Measure X) (ν : Measure Y) (S R : Set X)
    (a : X → Y → X) (D A : ℝ≥0∞) : Prop :=
  ∀ (f : X → ℝ≥0∞) (C : ℝ≥0∞), Measurable f →
    (∀ x,f x≠0 → x∈S) → (∀ x∈R,(∫⁻ y,f (a x y) ∂ν) ≤ D*C) →
      (∫⁻ x,f x ∂μ) ≤ A*C
variable {X₁ X₂ Y₁ Y₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (μ₁ : Measure X₁) (μ₂ : Measure X₂) (ν₁ : Measure Y₁) (ν₂ : Measure Y₂)
    [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂]
    {S₁ R₁ : Set X₁} {S₂ R₂ : Set X₂} {a₁ : X₁ → Y₁ → X₁} {a₂ : X₂ → Y₂ → X₂}
    {D₁ D₂ A₁ A₂ C : ℝ≥0∞}
omit [SFinite ν₁] in
theorem fibre_integral_two
    (h₁ : FibreIntegralBound μ₁ ν₁ S₁ R₁ a₁ D₁ A₁)
    (h₂ : FibreIntegralBound μ₂ ν₂ S₂ R₂ a₂ D₂ A₂)
    (ha₂ : ∀ x,Measurable (a₂ x))
    {f : X₁ → X₂ → ℝ≥0∞} (hf : Measurable (Function.uncurry f))
    (hs : ∀ x y,f x y≠0 → x∈S₁ ∧ y∈S₂)
    (hc : ∀ x∈R₁,∀ y∈R₂,(∫⁻ v,∫⁻ w,f (a₁ x v) (a₂ y w) ∂ν₂ ∂ν₁) ≤ D₁*D₂*C) :
    (∫⁻ x,∫⁻ y,f x y ∂μ₂ ∂μ₁) ≤ A₁*A₂*C := by
  have hm (y : X₂) : Measurable (fun z : X₁ × Y₂ => f z.1 (a₂ y z.2)) :=
    hf.comp (measurable_fst.prodMk ((ha₂ y).comp measurable_snd))
  have hb (y : X₂) (hy : y∈R₂) :
      (∫⁻ x,∫⁻ w,f x (a₂ y w) ∂ν₂ ∂μ₁) ≤ A₁*(D₂*C) := by
    apply h₁ _ (D₂*C) (hm y).lintegral_prod_right
    · intro x hx
      by_contra hn
      apply hx
      have he : ∀ w,f x (a₂ y w)=0 := by
        intro w
        by_contra h
        exact hn (hs x _ h).1
      simp only [he,lintegral_zero]
    · intro x hx
      exact (hc x hx y hy).trans_eq (by ac_rfl)
  have hM : Measurable (fun y => ∫⁻ x,f x y ∂μ₁) := hf.lintegral_prod_left
  have hS : ∀ y,(∫⁻ x,f x y ∂μ₁)≠0 → y∈S₂ := by
    intro y hy
    by_contra hn
    apply hy
    have he : ∀ x,f x y=0 := by
      intro x
      by_contra h
      exact hn (hs x y h).2
    simp only [he,lintegral_zero]
  have hC : ∀ y∈R₂,(∫⁻ w,∫⁻ x,f x (a₂ y w) ∂μ₁ ∂ν₂) ≤ D₂*(A₁*C) := by
    intro y hy
    have hm' : Measurable (fun z : Y₂ × X₁ => f z.2 (a₂ y z.1)) :=
      hf.comp (measurable_snd.prodMk ((ha₂ y).comp measurable_fst))
    rw [lintegral_lintegral_swap hm'.aemeasurable]
    exact (hb y hy).trans_eq (by ac_rfl)
  rw [lintegral_lintegral_swap hf.aemeasurable]
  exact (h₂ _ (A₁*C) hM hS hC).trans_eq (by ac_rfl)
end
end Matrices
