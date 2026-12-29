module

public import Proofs.TensorBound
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

theorem power_log_tangent {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    Real.log x - Real.log a ≤ (x-a)/a := by
  rw [←Real.log_div hx.ne' ha.ne',sub_div,div_self ha.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hx ha)

theorem power_log_chord {u v w q : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (he : u=q*v+(1-q)*w) :
    q*Real.log v + (1-q)*Real.log w ≤ Real.log u := by
  have h1 := mul_le_mul_of_nonneg_left (power_log_tangent hv hu) hq
  have h2 := mul_le_mul_of_nonneg_left (power_log_tangent hw hu) (sub_nonneg.mpr hq')
  have hz : q*((v-u)/u)+(1-q)*((w-u)/u)=0 := by field_simp;linarith
  linarith

theorem upper_nn_integrable {R : ℝ≥0} (hm : ∀ᵐ x ∂μ, x ≤ R)
    {G : ℝ≥0 → ℝ} (hc : Continuous G) : Integrable G μ := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=0) (b:=R)).exists_bound_of_continuousOn hc.continuousOn
  exact Integrable.of_bound hc.aestronglyMeasurable C (hm.mono fun x hx => hC x ⟨x.2,hx⟩)

theorem normal_positive (hh : 0 < h) (hhb : h*b < 1) (F : Matrix κ ι ℂ) (x : ι → ℝ≥0) :
    0 < normalDet h b F x := div_pos (zero_lt_one.trans_le (power_ge_one _ _))
      (prod_pos fun _ _ => tilt_pos hh hhb _)

theorem normal_log_cont (hh : 0 < h) (hhb : h*b < 1) (F : Matrix κ ι ℂ) :
    Continuous (fun x => Real.log (normalDet h b F x)) := by
  refine Continuous.log ?_ (fun x => (normal_positive hh hhb _ x).ne')
  unfold normalDet
  apply Continuous.div
  · have hc : Continuous (fun x : ι → ℝ≥0 => 1+powerMatrix F x) := by
      refine continuous_const.add ((continuous_const.matrix_mul (Continuous.matrix_diagonal ?_)).matrix_mul
        continuous_const)
      apply continuous_pi
      intro i
      exact Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp (continuous_apply i))
    exact Complex.continuous_re.comp hc.matrix_det
  · apply continuous_finsetProd;intro i _;unfold tilt;fun_prop
  intro x;exact (prod_pos fun i _ => tilt_pos hh hhb (x i)).ne'

theorem normal_affine (hh : 0 < h) (hb : 0 < b) (hhb : h*b < 1) (F : Matrix κ ι ℂ)
    (i : ι) (w : ι → ℝ≥0) :
    ∃ c : ℝ, ∀ x, normalDet h b F (update w i x) =
      normalDet h b F (update w i b) + centred h b x*c := by
  refine ⟨-(1-h*b)/b * (normalDet h b F (update w i 0) - normalDet h b F (update w i b)),fun x => ?_⟩
  rw [normal_interpolate F w i hh hb hhb x];ring

theorem upper_chord (hh : 0 < h) (hb : 0 < b) (hhb : h*b < 1)
    (hc : ∫ t, centred h b t ∂μ = 0)
    {R : ℝ≥0} (hR : b < R) (hm : ∀ᵐ x ∂μ, x ≤ R)
    (hp : p = b*tilt h b R/R) {A C : ℝ}
    (f : ℝ≥0 → ℝ) (hf : ∀ x, 0 < f x) (he : ∀ x, f x = A+centred h b x*C) :
    0 ≤ ∫ x, Real.log (f x) - (p*Real.log (f R)+(1-p)*Real.log (f 0)) ∂μ := by
  have hR' : (0:ℝ) < R := hb.trans hR
  have ht := tilt_pos hh hhb R
  let d := (1-h*b)*tilt h b R/R
  let q (x : ℝ≥0) := (x:ℝ)*tilt h b R/(R*tilt h b x)
  have heq (x) : q x=p+centred h b x*d := by
    have hu := tilt_pos hh hhb x
    unfold q d
    rw [hp,centred];field_simp;unfold tilt;ring
  have h0 := tilt_pos hh hhb 0
  have hlin (x) : f x = q x*f R+(1-q x)*f 0 := by
    have hu := tilt_pos hh hhb x
    rw [he,he,he,centred,centred,centred]
    unfold q
    field_simp
    simp only [tilt,NNReal.coe_zero];ring
  have hf' : Continuous f := by
    rw [show f = fun x => A+centred h b x*C from funext he]
    apply continuous_const.add
    apply Continuous.mul _ continuous_const
    exact Continuous.div (by fun_prop) (by unfold tilt;fun_prop) (fun x => (tilt_pos hh hhb x).ne')
  have hi := upper_nn_integrable (μ:=μ) hm (hf'.log (fun x => (hf x).ne'))
  let g (x) := centred h b x*(d*(Real.log (f R)-Real.log (f 0)))
  have hg : Integrable g μ := (centred_integrable hh hhb).mul_const _
  have hz : (∫ x, g x ∂μ) = 0 := by unfold g;rw [integral_mul_const,hc,zero_mul]
  apply le_trans hz.ge
  refine integral_mono_ae hg (hi.sub (integrable_const _)) (hm.mono fun x hx => ?_)
  have hu := tilt_pos hh hhb x
  have hq : 0 ≤ q x := by unfold q;positivity
  have hq' : q x ≤ 1 := by
    unfold q
    rw [div_le_one (by positivity)]
    unfold tilt
    linarith only [mul_nonneg (sub_nonneg.mpr (show (x:ℝ) ≤ R from hx)) (sub_nonneg.mpr hhb.le)]
  have hs := power_log_chord (hf x) (hf R) (hf 0) hq hq' (hlin x)
  rw [heq] at hs
  dsimp only [g,Pi.sub_apply]
  linarith

end ManovaMoments
