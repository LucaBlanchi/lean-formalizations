module

public import Proofs.IntegratePower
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

theorem integral_log_bound {X : Type} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {D : ℝ} (hd : 0 < D) {u v w : X → ℝ}
    (hu : Integrable u ν) (hv : Integrable v ν) (hp : ∀ x, 0 < u x)
    (hu' : (∫ x, u x ∂ν) = D) (hw : ∀ x, 0 ≤ w x)
    (he : ∀ x, w x = Real.log (u x) + v x) :
    Integrable w ν ∧ (∫ x, w x ∂ν) ≤ Real.log D + ∫ x, v x ∂ν := by
  let c := Real.log D - 1
  let g (x : X) := c + u x/D + v x
  have hc : Integrable (fun _ : X => c) ν := integrable_const _
  have hg : Integrable g ν := (hc.add (hu.div_const D)).add hv
  have hl (x : X) : w x ≤ g x := by
    have hh := Real.log_le_sub_one_of_pos (div_pos (hp x) hd)
    rw [Real.log_div (hp x).ne' hd.ne'] at hh
    rw [he];unfold g c;linarith
  have hw' : Integrable w ν := by
    apply hg.mono'
    · rw [show w = fun x => Real.log (u x) + v x from funext he]
      exact hu.aemeasurable.log.aestronglyMeasurable.add hv.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hw x)];exact hl x
  refine ⟨hw',(integral_mono hw' hg hl).trans_eq ?_⟩
  unfold g
  rw [integral_add (f:=fun x => c+u x/D) (hc.add (hu.div_const D)) hv,integral_add hc (hu.div_const D),
    integral_div,hu',div_self hd.ne',integral_const]
  simp [c]

theorem iid_log_estimate (hh : 0 < h) (hh' : h ≤ 1) (hb : 0 < b) (hhb : h*b < 1)
    (hc : ∫ t, centred h b t ∂μ = 0)
    (hi : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ) (F : Matrix κ ι ℂ) :
    Integrable (fun x => Real.log (powerDet F x)) (Measure.pi (fun _ : ι => μ)) ∧
    (∫ x, Real.log (powerDet F x) ∂Measure.pi (fun _ : ι => μ)) ≤
      Real.log (powerDet F (fun _ => b)) + Fintype.card ι * ∫ t, Real.log (tilt h b t) ∂μ := by
  let ν := Measure.pi (fun _ : ι => μ)
  let v (i : ι) (x : ι → ℝ≥0) := Real.log (tilt h b (x i))
  have hi' := log_tilt_integrable hh hh' hhb hi
  have hv (i : ι) (_ : i∈univ) : Integrable (v i) ν :=
    (measurePreserving_eval (fun _ : ι => μ) i).integrable_comp_of_integrable hi'
  have he (i : ι) : (∫ x, v i x ∂ν) = ∫ t, Real.log (tilt h b t) ∂μ :=
    integral_comp_eval (μ:=fun _ : ι => μ) (i:=i) hi'.aestronglyMeasurable
  have hn := normal_mean hh hb hhb hc F
  have hd (x) : 0 < powerDet F x := lt_of_lt_of_le zero_lt_one (power_ge_one _ _)
  have ht (x : ι → ℝ≥0) : 0 < ∏ i, tilt h b (x i) := prod_pos fun i _ => tilt_pos hh hhb _
  have hw (x : ι → ℝ≥0) : Real.log (powerDet F x) =
      Real.log (normalDet h b F x) + ∑ i, v i x := by
    rw [normalDet,Real.log_div (hd x).ne' (ht x).ne',
      Real.log_prod (fun i _ => (tilt_pos hh hhb (x i)).ne')]
    exact (sub_add_cancel _ _).symm
  have hres := integral_log_bound (hd (fun _ => b)) hn.1 (integrable_finsetSum univ hv)
    (fun x => div_pos (hd x) (ht x)) hn.2 (fun x => Real.log_nonneg (power_ge_one F x)) hw
  refine ⟨hres.1,hres.2.trans_eq ?_⟩
  rw [integral_finsetSum univ hv]
  simp only [he,sum_const,card_univ,nsmul_eq_mul]

end ManovaMoments
