module

public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace Matrices
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal
noncomputable section

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

theorem additive_haar_cross (ν μ : Measure G) [SFinite ν] [SFinite μ]
    [IsMulLeftInvariant ν] [IsMulRightInvariant μ] [IsInvInvariant μ]
    {f g : G → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x ∂ν) * (∫⁻ y, g y ∂μ) = (∫⁻ y, f y ∂μ) * (∫⁻ x, g x ∂ν) := by
  let F (x y : G) := f x * g (y * x)
  have hF : Measurable (Function.uncurry F) :=
    (hf.comp measurable_fst).mul (hg.comp (measurable_snd.mul measurable_fst))
  have hl (x : G) : (∫⁻ y, F x y ∂μ) = f x * ∫⁻ y, g y ∂μ := by
    unfold F
    erw [lintegral_const_mul _ (hg.comp (measurable_mul_const x)),lintegral_mul_right_eq_self]
  have hr (y : G) : (∫⁻ x, F x y ∂ν) = ∫⁻ z, f (y⁻¹ * z) * g z ∂ν := by
    rw [← lintegral_mul_left_eq_self (μ:=ν) (fun z => f (y⁻¹ * z) * g z) y]
    simp only [inv_mul_cancel_left,F]
  have ht := lintegral_lintegral_swap (μ:=ν) (ν:=μ) hF.aemeasurable
  simp_rw [hl,hr] at ht
  rw [lintegral_mul_const _ hf] at ht
  refine ht.trans ?_
  rw [lintegral_lintegral_swap]
  · have hh (z : G) : (∫⁻ y, f (y⁻¹ * z) * g z ∂μ) = (∫⁻ y, f y ∂μ) * g z := by
      erw [lintegral_mul_const _ (hf.comp (measurable_inv.mul measurable_const)),
        lintegral_inv_eq_self (fun y => f (y * z)),lintegral_mul_right_eq_self]
    simp_rw [hh]
    rw [lintegral_const_mul _ hg]
  · exact ((hf.comp (measurable_fst.inv.mul measurable_snd)).mul
      (hg.comp measurable_snd)).aemeasurable

theorem additive_haar_ratio (ν μ : Measure G) [SFinite ν] [SFinite μ]
    [IsMulLeftInvariant ν] [IsMulRightInvariant μ] [IsInvInvariant μ]
    {f : G → ℝ≥0∞} (hf : Measurable f) {c : ℝ≥0∞}
    (h : (∫⁻ x, f x ∂ν) = c * (∫⁻ x, f x ∂μ))
    (h0 : (∫⁻ x, f x ∂μ) ≠ 0) (ht : (∫⁻ x, f x ∂μ) ≠ ∞) :
    ν = c • μ := by
  ext s hs
  have he := additive_haar_cross ν μ hf ((measurable_const (a:=(1:ℝ≥0∞))).indicator hs)
  erw [h,lintegral_indicator_one hs,lintegral_indicator_one hs,
    mul_right_comm, mul_comm (∫⁻ x, f x ∂μ)] at he
  rw [Measure.smul_apply,smul_eq_mul]
  exact ((ENNReal.mul_left_inj h0 ht).mp he).symm

end
end Matrices
