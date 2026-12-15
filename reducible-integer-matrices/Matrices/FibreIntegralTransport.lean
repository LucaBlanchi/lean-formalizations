module

public import Matrices.FibreIntegralTensor

@[expose] public section
namespace Matrices
open MeasureTheory
open scoped ENNReal
noncomputable section
variable {X X' Y Y' : Type*} [MeasurableSpace X] [MeasurableSpace X']
    [MeasurableSpace Y] [MeasurableSpace Y']
    (μ : Measure X) (μ' : Measure X') (ν : Measure Y) (ν' : Measure Y')
    (e : X ≃ᵐ X') (v : Y ≃ᵐ Y') (he : MeasurePreserving e μ μ') (hv : MeasurePreserving v ν ν')
    {S R : Set X} {S' R' : Set X'} {a : X → Y → X} {a' : X' → Y' → X'} {D A : ℝ≥0∞}
include he hv in
theorem FibreIntegralBound.transport (h : FibreIntegralBound μ' ν' S' R' a' D A)
    (hs : ∀ x,x∈S ↔ e x∈S') (hr : ∀ x,x∈R ↔ e x∈R')
    (ha' : ∀ x,Measurable (a' x)) (hc : ∀ x y,e (a x y)=a' (e x) (v y)) :
    FibreIntegralBound μ ν S R a D A := by
  intro f C hf hfs hfc
  let g (x : X') := f (e.symm x)
  have hg : Measurable g := hf.comp e.symm.measurable
  have hgs : ∀ x,g x≠0 → x∈S' := by
    intro x hx
    simpa only [e.apply_symm_apply] using (hs (e.symm x)).mp (hfs _ hx)
  have hgc : ∀ x∈R',(∫⁻ y,g (a' x y) ∂ν') ≤ D*C := by
    intro x hx
    have hm : Measurable (fun y => g (a' x y)) := hg.comp (ha' x)
    calc
      _ = ∫⁻ y,g (a' x (v y)) ∂ν := (hv.lintegral_comp hm).symm
      _ = ∫⁻ y,f (a (e.symm x) y) ∂ν := by
        apply lintegral_congr
        intro y
        have heq : a' x (v y) = e (a (e.symm x) y) := by rw [hc,e.apply_symm_apply]
        rw [heq]
        exact congrArg f (e.symm_apply_apply _)
      _ ≤ _ := hfc _ ((hr _).mpr (by simpa only [e.apply_symm_apply] using hx))
  have hb := h g C hg hgs hgc
  have hi : ∫⁻ x,g x ∂μ' = ∫⁻ x,f x ∂μ := by
    have hback : MeasurePreserving e.symm μ' μ := MeasurePreserving.symm e he
    exact hback.lintegral_comp hf
  rwa [hi] at hb
end
end Matrices
