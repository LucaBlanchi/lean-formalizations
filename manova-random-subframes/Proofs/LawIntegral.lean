module

public import Proofs.Wachter
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Real Set MeasureTheory

variable {γ p z ρ e : ℝ} {f g : ℝ → ℝ}
namespace Interior
variable (h : Interior γ p)
include h

theorem integrable (hf : ContinuousOn f (Icc 0 1)) :
    IntegrableOn (fun x => weight γ p x*f x) (bulk γ p) := by
  have hw := h.weight_eval.1
  unfold bulk at *
  have ht := (integrableOn_Icc_iff_integrableOn_Ioo (μ:=MeasureTheory.volume) (f:=weight γ p)).mpr hw
  refine (ht.mul_continuousOn (hf.mono ?_) isCompact_Icc).mono_set Ioo_subset_Icc_self
  exact fun x hx => ⟨by linarith [hx.1,h.edges.1],by linarith [hx.2,h.edges.2]⟩

theorem sigma_congr (hf : ∀ x ∈ Icc (0:ℝ) 1, f x = g x) :
    sigmaLaw γ p f = sigmaLaw γ p g := by
  have he : EqOn (fun x => weight γ p x*f x) (fun x => weight γ p x*g x) (bulk γ p) :=
    fun x hx => congrArg (weight γ p x * ·) (hf x ⟨(h.bounds hx).1.le,(h.bounds hx).2.le⟩)
  rw [sigmaLaw,sigmaLaw,setIntegral_congr_fun (show MeasurableSet (bulk γ p) from measurableSet_Ioo) he,
    hf _ (left_mem_Icc.mpr zero_le_one),hf _ (right_mem_Icc.mpr zero_le_one)]

omit h in
theorem sigma_mul (γ p c : ℝ) (f : ℝ → ℝ) :
    sigmaLaw γ p (fun x => c*f x) = c*sigmaLaw γ p f := by
  unfold sigmaLaw
  simp_rw [mul_left_comm (weight γ p _) c,integral_const_mul]
  ring

theorem sigma_add (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) :
    sigmaLaw γ p (fun x => f x+g x) = sigmaLaw γ p f + sigmaLaw γ p g := by
  unfold sigmaLaw
  simp_rw [mul_add,integral_add (h.integrable hf) (h.integrable hg)]
  ring

theorem sigma_sub (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) :
    sigmaLaw γ p (fun x => f x-g x) = sigmaLaw γ p f - sigmaLaw γ p g := by
  unfold sigmaLaw
  simp_rw [mul_sub,integral_sub (h.integrable hf) (h.integrable hg)]
  ring

theorem sigma_y (hz : 0 < z)
    (hy : e < 1) (he : e*(1-p*e)*z=(γ-p*e)*(1-e)) :
    sigmaLaw γ p (fun x => x/(x+z)) = e := by
  let t := p+γ+z-2*p*(1+z)*e
  have hp := h.hp
  have ht : 0 ≤ t := by
    apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr hy)
    unfold t
    linarith [mul_nonneg (mul_pos hp (by positivity : 0 < 1+z)).le (sq_nonneg (1-e)),
      mul_pos hz (sub_pos.mpr h.hq)]
  have ht2 : t^2=(arcMid γ p+z)^2-(radius γ p)^2 := by
    unfold t;rw [h.r_sq,arcMid]
    linear_combination -4*p*(1+z)*he
  have hh := h.sigma_resolvent hz ht ht2
  unfold t at hh
  apply mul_left_cancel₀ (by positivity : 2*p*(1+z)≠0)
  linarith

theorem sigma_gain (hr : 0 < ρ) (hb : Benchmark γ p ρ e) :
    sigmaLaw γ p (fun x => ρ*x/(γ+ρ*x)) = e := by
  have hg := h.hg
  have hz : 0 < γ/ρ := by positivity
  have he : e*(1-p*e)*(γ/ρ)=(γ-p*e)*(1-e) := by
    rw [hb.2.2.2];field_simp
  refine (h.sigma_congr (g:=fun x => x/(x+γ/ρ)) ?_).trans (h.sigma_y hz hb.2.1 he)
  intro x hx
  have := hx.1
  field_simp;ring

theorem sigma_error (hr : 0 < ρ) (hb : Benchmark γ p ρ e) :
    sigmaLaw γ p (fun x => (1+ρ*(x/γ))⁻¹) = 1-e := by
  have hg := h.hg
  have ht (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : γ+ρ*x ≠ 0 := by have := hx.1;positivity
  have hc : ContinuousOn (fun x => ρ*x/(γ+ρ*x)) (Icc 0 1) := by fun_prop (disch:=assumption)
  refine (h.sigma_congr (g:=fun x => 1-ρ*x/(γ+ρ*x)) ?_).trans ?_
  · intro x hx
    have := hx.1
    field_simp;ring
  rw [h.sigma_sub continuousOn_const hc,h.sigma_gain hr hb,h.sigma_one]

end Interior
end ManovaMoments
