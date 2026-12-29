module

public import Proofs.RandomPower
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Real MeasureTheory Finset Function
open scoped NNReal
open Matrix
open scoped ComplexOrder
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {γ p h : ℝ} {μ : Measure ℝ≥0} [IsProbabilityMeasure μ] {b : ℝ≥0}

theorem centred_identity (hh : 0 < h) (hhb : h*b < 1) (x : ℝ≥0) :
    centred h b x = (1-1/tilt h b x)/h := by
  have ht := tilt_pos hh hhb x
  rw [centred]
  field_simp
  unfold tilt
  ring

theorem tilt_lower (hh : 0 ≤ h) (x : ℝ≥0) : 1 - h*b ≤ tilt h b x := by
  unfold tilt
  linarith [mul_nonneg hh (show 0 ≤ (x:ℝ) from x.2)]

theorem centred_integrable (hh : 0 < h) (hhb : h*b < 1) : Integrable (centred h b) μ := by
  have hn : 0 < 1-h*b := by linarith
  apply Integrable.of_bound (C:=(1+1/(1-h*b))/h)
  · apply Measurable.aestronglyMeasurable
    unfold centred tilt
    fun_prop
  refine Filter.Eventually.of_forall fun x => ?_
  have he := one_div_le_one_div_of_le hn (tilt_lower hh.le x)
  rw [Real.norm_eq_abs,centred_identity hh hhb,abs_div,abs_of_pos hh]
  apply div_le_div_of_nonneg_right _ hh.le
  have h0 := one_div_pos.mpr (tilt_pos hh hhb x)
  rw [abs_le]
  constructor <;> linarith

theorem log_tilt_integrable (hh : 0 < h) (hh' : h ≤ 1) (hhb : h*b < 1)
    (hi : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ) :
    Integrable (fun x => Real.log (tilt h b x)) μ := by
  have hn : 0 < 1-h*b := by linarith
  apply (hi.add (integrable_const |Real.log (1-h*b)|)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold tilt
    fun_prop
  refine Filter.Eventually.of_forall fun x => ?_
  have hx : 0 ≤ (x:ℝ) := x.2
  have hb : 0 ≤ (b:ℝ) := b.2
  have ht : tilt h b x ≤ 1+x := by
    unfold tilt
    linarith [mul_le_of_le_one_left hx hh',mul_nonneg hh.le hb]
  have hl := Real.log_le_log hn (tilt_lower hh.le x)
  have hu := Real.log_le_log (tilt_pos hh hhb x) ht
  rw [Real.norm_eq_abs,abs_le]
  simp only [Pi.add_apply]
  constructor
  · linarith [Real.log_nonneg (show 1 ≤ 1+(x:ℝ) by linarith),neg_le_abs (Real.log (1-h*b))]
  linarith [abs_nonneg (Real.log (1-h*b))]

theorem normal_mean (hh : 0 < h) (hb : 0 < b) (hhb : h*b < 1)
    (hc : ∫ t, centred h b t ∂μ = 0) (F : Matrix κ ι ℂ) :
    Integrable (normalDet h b F) (Measure.pi (fun _ : ι => μ)) ∧
    (∫ x, normalDet h b F x ∂Measure.pi (fun _ : ι => μ)) = powerDet F (fun _ => b) := by
  have hm := resample_mean ((centred_integrable (μ:=μ) hh hhb).const_mul (-(1-h*b)/b))
    (by rw [integral_const_mul,hc,mul_zero]) (normalDet h b F)
    (fun i w => normal_interpolate F w i hh hb hhb)
  exact ⟨hm.1,hm.2.trans (by simp [normalDet,tilt])⟩
end ManovaMoments
