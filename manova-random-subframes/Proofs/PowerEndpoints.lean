module

public import Proofs.SoftSplit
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

def contrast (μ : Measure ℝ≥0) (h : ℝ) (b : ℝ≥0) : ℝ :=
  let m := ∫ x, centred h b x^2 ∂μ
  1/((1+1/(1-h*b))/h+m/b+h*m)*m

theorem soft_split (hh : 0 < h) (hb : 0 < b) (hhb : h*b < 1)
    (hc : ∫ t, centred h b t ∂μ = 0)
    (hv : 0 < μ {x | x ≠ b}) :
    ∃ a c : ℝ≥0, 0 < a ∧ a < b ∧ b < c ∧ centred h b a + centred h b c = 0 ∧
    h * contrast μ h b < 1 ∧ 0 < contrast μ h b ∧
    (a:ℝ) = b - contrast μ h b/(1+h*contrast μ h b) ∧
    (c:ℝ) = b + contrast μ h b/(1-h*contrast μ h b) ∧
      ∀ (A C : ℝ) (f : ℝ≥0 → ℝ), (∀ x, 0 < f x) → (∀ x, f x = A+centred h b x*C) →
      0 ≤ ∫ x, -Real.log (f x) - ((1/2)* -Real.log (f c)+(1-1/2)* -Real.log (f a)) ∂μ := by
  let Z := centred h b
  let K := (1+1/(1-h*b))/h
  have hn := sub_pos.mpr hhb
  have hk : 0 < K := by unfold K;positivity
  have hb' : (0:ℝ) < b := hb
  have hz (x) : |Z x| ≤ K := by
    have hl := one_div_le_one_div_of_le hn (tilt_lower hh.le x)
    unfold Z K
    rw [centred_identity hh hhb,abs_div,abs_of_pos hh]
    apply div_le_div_of_nonneg_right _ hh.le
    have h0 := one_div_pos.mpr (tilt_pos hh hhb x)
    rw [abs_le]
    constructor <;> linarith
  let m := ∫ x, Z x^2 ∂μ
  have hi : Integrable Z μ := centred_integrable hh hhb
  have hi' : Integrable (fun x => Z x^2) μ := by
    refine Integrable.of_bound (hi.aestronglyMeasurable.pow _) (K^2) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hz x) _
  have hm : 0 < m := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) hi').mpr
    apply lt_of_lt_of_le hv (measure_mono ?_)
    intro x hx
    have hx' : (x:ℝ) ≠ b := fun he => hx (NNReal.eq he)
    exact pow_ne_zero _ (div_ne_zero (sub_ne_zero.mpr hx') (tilt_pos hh hhb x).ne')
  let L := K+m/b+h*m
  let d := 1/L
  have hL : 0 < L := by unfold L;positivity
  have hd : 0 < d := by unfold d;positivity
  have hM : d*m < b := by
    unfold d
    rw [one_div,inv_mul_lt_iff₀ hL,←div_lt_iff₀ hb']
    unfold L;linarith [mul_pos hh hm]
  have hM' : h*(d*m)<1 := by
    rw [mul_left_comm];unfold d
    rw [one_div,inv_mul_lt_iff₀ hL]
    unfold L;linarith [div_pos hm hb']
  have hd' (x) : |d * Z x| ≤ 1 := by
    rw [abs_mul,abs_of_pos hd]
    unfold d;rw [one_div,inv_mul_le_iff₀ hL]
    unfold L;linarith [div_pos hm hb',mul_pos hh hm,hz x]
  have hq : 0 < 1+h*(d*m) := by positivity
  have hlow : 0 < (b:ℝ) - d*m/(1+h*(d*m)) := by
    rw [sub_pos,div_lt_iff₀ hq]
    linarith [mul_pos hb' (mul_pos hh (mul_pos hd hm))]
  have hh' := sub_pos.mpr hM'
  let a : ℝ≥0 := ⟨_,hlow.le⟩
  let c : ℝ≥0 := ⟨(b:ℝ)+d*m/(1-h*(d*m)),by positivity⟩
  have ha : Z a = -d*m := by
    change ((b:ℝ)-d*m/(1+h*(d*m))-b)/(1+h*((b:ℝ)-d*m/(1+h*(d*m))-b)) = _
    field_simp;ring
  have hc' : Z c = d*m := by
    unfold Z centred
    rw [div_eq_iff (tilt_pos hh hhb c).ne',tilt]
    change (b:ℝ)+d*m/(1-h*(d*m))-b = d*m*(1+h*((b:ℝ)+d*m/(1-h*(d*m))-b))
    linarith only [div_mul_cancel₀ (d*m) hh'.ne']
  exact ⟨a,c,hlow,sub_lt_self _ (div_pos (mul_pos hd hm) hq),
    lt_add_of_pos_right _ (div_pos (mul_pos hd hm) hh'),
    by change Z a+Z c=0;rw [ha,hc'];ring,hM',mul_pos hd hm,rfl,rfl,fun _ _ f hf he => lower_chord hi hi' hc rfl hd' ha hc' f hf he⟩

end ManovaMoments
