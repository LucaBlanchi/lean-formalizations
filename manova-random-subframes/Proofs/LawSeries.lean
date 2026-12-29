module

public import Proofs.Tails
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Real Set MeasureTheory PowerSeries

variable {γ p z ρ e : ℝ} {f g : ℝ → ℝ}
namespace Interior
variable (h : Interior γ p)
include h
theorem sigma_tail_cont (n : ℕ) :
    ContinuousAt (fun t => sigmaLaw γ p (fun x => x^n/(1-t*x))) 0 := by
  let F (t x : ℝ) := x^n/(1+t*x)
  let D (t x : ℝ) := (-x^n*x)/(1+t*x)^2
  have hd (t : ℝ) (ht : -1/2 < t) (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
      1/2 ≤ 1+t*x := by nlinarith [hx.1,hx.2]
  have he : HasDerivAt (fun t => sigmaLaw γ p (F t)) (sigmaLaw γ p (D 0)) 0 := by
    refine h.sigma_diff (F:=F) (D:=D) (L:=4) (by norm_num : (-1:ℝ)/2 < 0) ?_ ?_ ?_ ?_
    · intro t ht
      exact ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => by linarith [hd t ht x hx]
    · simp [D];fun_prop
    · intro t ht x hx
      have hh := hd t ht x hx
      have hp := pow_le_one₀ hx.1 hx.2 (n:=n)
      have := hx.1
      unfold D;rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (1+t*x)),abs_mul,abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ x^n),abs_of_nonneg hx.1,
        div_le_iff₀ (by nlinarith : 0 < (1+t*x)^2)]
      nlinarith [hx.2]
    · intro t ht x hx
      have hh : 1+t*x≠0 := by linarith [hd t ht x hx]
      convert (hasDerivAt_const t (x^n)).div (((hasDerivAt_id' t).mul_const x).const_add 1) hh using 1
      unfold D;ring
  have hh : ContinuousAt (fun t => sigmaLaw γ p (F t)) (-0) := by simpa using he.continuousAt
  have hm := hh.comp (continuousAt_id.neg (x:=(0:ℝ)))
  simpa only [Function.comp_def,id_eq,F,neg_mul,←sub_eq_add_neg] using hm

theorem sigma_series :
    Jets (fun t => sigmaLaw γ p (fun x => 1/(1-t*x)))
      (PowerSeries.mk (fun n => (sigmaLaw γ p (fun x => x^n):ℂ))) := by
  refine ⟨fun n t => sigmaLaw γ p (fun x => x^n/(1-t*x)),by simp,h.sigma_tail_cont,
    fun n => by simp,?_⟩
  intro n t ht
  simp only [zero_mul,sub_zero,div_one]
  have hD (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : 1-t*x ≠ 0 := by nlinarith [hx.1]
  have hc : ContinuousOn (fun x => x^(n+1)/(1-t*x)) (Icc 0 1) := by fun_prop (disch:=assumption)
  rw [←sigma_mul,←h.sigma_add (f:=fun x => x^n) (g:=fun x => t*(x^(n+1)/(1-t*x))) (by fun_prop) (continuousOn_const.mul hc)]
  apply h.sigma_congr
  intro x hx
  have := hD x hx
  rw [pow_succ];field_simp;ring

theorem sigma_quad :
    let w := C (p:ℂ) * (PowerSeries.mk (fun n => (sigmaLaw γ p (fun x => x^n):ℂ)) - 1)
    w*(1+w) = X*(C (γ:ℂ)+w)*(C (p:ℂ)+w) := by
  let w := C (p:ℂ) * (PowerSeries.mk (fun n => (sigmaLaw γ p (fun x => x^n):ℂ)) - 1)
  let v (t : ℝ) := p * (sigmaLaw γ p (fun x => 1/(1-t*x)) + -1)
  have he : Jets v w := by
    simpa only [v,w,Complex.ofReal_neg,Complex.ofReal_one,map_neg,map_one,sub_eq_add_neg] using
      (Jets.const p).mul (h.sigma_series.add (Jets.const (-1)))
  have hj : Jets (fun _ => 1) 1 := by simpa using Jets.const 1
  apply (he.mul (hj.add he)).unique ((Jets.id.mul ((Jets.const γ).add he)).mul ((Jets.const p).add he))
  intro t ht
  let z := -1/t
  have hz : 0 < z := div_pos_of_neg_of_neg (by norm_num) ht
  have hg := h.hg
  have hp := h.hp
  have hρ : 0 < γ/z := by positivity
  obtain ⟨y,hy,_⟩ := benchmark_exists hg hp h.hq hρ
  have hh : v t = -p*y := by
    have hu : sigmaLaw γ p (fun x => 1/(1-t*x)) = 1-y := by
      refine (h.sigma_congr (g:=fun x => (1+(γ/z)*(x/γ))⁻¹) ?_).trans (h.sigma_error hρ hy)
      intro x _
      rw [one_div];congr 1
      unfold z;field_simp;ring
    unfold v;rw [hu];ring
  rw [hh]
  have hq := hy.2.2.2
  unfold z at hq
  field_simp at hq
  linear_combination -p*hq

end Interior
end ManovaMoments
