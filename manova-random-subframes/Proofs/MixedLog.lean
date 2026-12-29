module

public import Proofs.BernoulliCap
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

theorem mixed_integrable (hh : 0 < h) (hh' : h ≤ 1) (hb : 0 < b) (hhb : h*b < 1)
    (hc : ∫ t, centred h b t ∂μ = 0)
    (hi : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ) (F : Matrix κ ι ℂ)
    (s : Finset ι) (w : ι → ℝ≥0) :
    Integrable (fun x => Real.log (normalDet h b F (resample s x w))) (Measure.pi (fun _ : ι => μ)) := by
  let ν := Measure.pi (fun _ : ι => μ)
  let N (x) := normalDet h b F (resample s x w)
  let q (x) := -(1-h*b)/b * centred h b x
  have hn : ∀ i y t, N (update y i t) =
       N (update y i b)+q t*(N (update y i 0) - N (update y i b)) := by
    intro i y t
    by_cases hmem : i∈s
    · have he (z) : resample s (update y i z) w=resample s y w := by
        ext j;by_cases hj : j=i
        · subst j;simp [resample,hmem]
        simp [resample,hj]
      simp [N,he]
    have he (z) : resample s (update y i z) w=update (resample s y w) i z := by
      ext j;by_cases hj : j=i
      · subst j;simp [resample,hmem]
      simp [resample,hj]
    simp only [N,he]
    exact normal_interpolate _ _ _ hh hb hhb _
  have hn' := resample_mean ((centred_integrable (μ:=μ) hh hhb).const_mul (-(1-h*b)/b))
    (by rw [integral_const_mul,hc,mul_zero]) N hn
  let v (i : ι) (x : ι → ℝ≥0) := Real.log (tilt h b (resample s x w i))
  have hi' := log_tilt_integrable hh hh' hhb hi
  have hv (i : ι) (_ : i∈univ) : Integrable (v i) ν := by
    by_cases hmem : i∈s
    · simp [v,resample,hmem]
    simp only [v,resample,hmem,ite_false]
    exact (measurePreserving_eval (fun _ : ι => μ) i).integrable_comp_of_integrable hi'
  have hw (x : ι → ℝ≥0) : Real.log (powerDet F (resample s x w)) =
      Real.log (N x) + ∑ i, v i x := by
    have ht (i) : 0 < tilt h b (resample s x w i) := tilt_pos hh hhb _
    unfold N
    rw [normalDet,Real.log_div (zero_lt_one.trans_le (power_ge_one _ _)).ne'
      (prod_pos fun i _ => ht i).ne',Real.log_prod (fun i _ => (ht i).ne')]
    exact (sub_add_cancel _ _).symm
  have hp (x) : 0 < N x := normal_positive hh hhb _ _
  have hres := integral_log_bound (hp (fun _ => b)) hn'.1 (integrable_finsetSum univ hv)
    hp hn'.2 (fun x => Real.log_nonneg (power_ge_one F (resample s x w))) hw
  change Integrable (fun x => Real.log (N x)) ν
  simp_rw [show ∀ x, Real.log (N x) = Real.log (powerDet F (resample s x w)) - ∑ i, v i x
      from fun x => by rw [hw,add_sub_cancel_right]]
  exact hres.1.sub (integrable_finsetSum univ hv)

end ManovaMoments
