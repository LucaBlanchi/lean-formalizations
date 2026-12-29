module

public import Proofs.PowerRoot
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

def response (t : ℝ) (x : ℝ≥0) : ℝ := 1/(1+t*x)

theorem response_bounds {t : ℝ} (ht : 0 ≤ t) (x : ℝ≥0) :
    0 < response t x ∧ response t x ≤ 1 := by
  have he : 1 ≤ 1+t*x := le_add_of_nonneg_right (mul_nonneg ht x.2)
  exact ⟨one_div_pos.mpr (zero_lt_one.trans_le he),(one_div_le_one_div_of_le zero_lt_one he).trans_eq (by simp)⟩

theorem response_integrable {t : ℝ} (ht : 0 ≤ t) : Integrable (response t) μ :=
  Integrable.of_bound (by apply Measurable.aestronglyMeasurable;unfold response;fun_prop) 1
    (Filter.Eventually.of_forall fun x => by
      have hh := response_bounds ht x
      rw [Real.norm_eq_abs,abs_of_pos hh.1];exact hh.2)

theorem response_root (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < b)
    (hh : h=γ/(γ+b)) (hc : ∫ t, centred h b t ∂μ = 0) :
    ∃ r : ℝ, 0 < r ∧ r*(1-h*b) = h ∧ (∫ x, response r x ∂μ) = 1-h*b := by
  obtain ⟨hp,_,hq,hr⟩ := root_parameters hg hg' hb hh
  have hq' := sub_pos.mpr hr
  have he := (proxy_centred hg hg' hb hh).mpr hc
  let r := h/(1-h*b)
  refine ⟨r,div_pos hp hq',div_mul_cancel₀ _ hq'.ne',?_⟩
  have hu : response r = fun x => 1-proxy γ (h*b) x := by
    funext x
    have hv : γ-h*b = γ*h := by
      have hb' : (0:ℝ) < b := hb
      rw [hh];field_simp;ring
    rw [response,proxy,hv]
    have hx : 0 ≤ (x:ℝ) := x.2
    have ht : 0 < γ*(1-h*b)+γ*h*x := by positivity
    unfold r
    field_simp;ring
  rw [hu,integral_sub (integrable_const _) (proxy_integrable hg hg' hq.le),he];simp

theorem response_quadratic {r t A B : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    (ha : 0 < A) (hb : 0 ≤ B) (x : ℝ≥0) :
    (t-r)*(r*(A+B)/(r*A+t*B))*(B*response r x^2-A*(response r x-response r x^2)) ≤
      B*(t*response t x-r*response r x)-r*A*((1-response t x)-(1-response r x)) := by
  have hx : 0 ≤ (x:ℝ) := x.2
  have hd : 0 < r*A+t*B := by positivity
  have h1 : 0 < 1+r*x := by positivity
  have h2 : 0 < 1+t*x := by positivity
  apply sub_nonneg.mp
  rw [show B*(t*response t x-r*response r x)-r*A*((1-response t x)-(1-response r x)) -
      (t-r)*(r*(A+B)/(r*A+t*B))*(B*response r x^2-A*(response r x-response r x^2)) =
       (t-r)^2*(B-r*A*x)^2/((1+r*x)^2*(1+t*x)*(r*A+t*B)) by
    unfold response;field_simp;ring]
  positivity

end ManovaMoments
