module

public import Proofs.PowerEndpoints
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

theorem soft_comparison (hh : 0 < h) (hh' : h ≤ 1) (hb : 0 < b) (hhb : h*b < 1)
    (hc : ∫ t, centred h b t ∂μ = 0)
    (hi : Integrable (fun x : ℝ≥0 => Real.log (1+x)) μ)
    (hv : 0 < μ {x | x ≠ b}) :
    ∃ a c : ℝ≥0, 0 < a ∧ a < b ∧ b < c ∧ centred h b a + centred h b c = 0 ∧
    h * contrast μ h b < 1 ∧ 0 < contrast μ h b ∧
    (a:ℝ) = b - contrast μ h b/(1+h*contrast μ h b) ∧
    (c:ℝ) = b + contrast μ h b/(1-h*contrast μ h b) ∧
    ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      (F : Matrix κ ι ℂ),
      (∫ x, Real.log (normalDet h b F x) ∂Measure.pi (fun _ : ι => μ)) ≤
      E (1/2) (fun v => Real.log (normalDet h b F (twoPower a c v))) := by
  obtain ⟨a,c,ha,hb',hc',he,hm,hn,hu,hw,hs⟩ := soft_split hh hb hhb hc hv
  refine ⟨a,c,ha,hb',hc',he,hm,hn,hu,hw,?_⟩
  intro ι κ _ _ _ _ F
  have ht := tensor_mean (a:=a) (c:=c) (by norm_num [Density] : Density (1/2))
    (G:=fun x => -Real.log (normalDet h b F x)) (normal_log_cont hh hhb F).neg
    (μ:=μ) (fun s w => (mixed_integrable hh hh' hb hhb hc hi F s w).neg)
    (fun i w => by
      obtain ⟨d,hd⟩ := normal_affine hh hb hhb F i w
      exact hs _ d _ (fun x => normal_positive hh hhb F (update w i x)) hd)
  simpa only [integral_neg,E,mul_neg,sum_neg_distrib,neg_le_neg_iff] using ht

theorem pair_params (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < b) (hh : h=γ/(γ+b))
    {a c : ℝ≥0} (ha : a < b) (hc : b < c) (he : centred h b a + centred h b c = 0) :
    ∃ r t : ℝ≥0, 0 < t ∧ t < r ∧ (c:ℝ)-a=(1+a/γ)*r ∧
      (1/2:ℝ) = t*tilt (γ/(γ+t)) t r/r ∧
      tilt h b a = tilt (γ/(γ+t)) t 0 ∧ tilt h b c = tilt (γ/(γ+t)) t r ∧
      Real.log (1+b/γ) = Real.log (1+a/γ) + Real.log (1+t/γ) := by
  let Q : ℝ := 1+a/γ
  have hQ : 0 < Q := by unfold Q;positivity
  have ha' : (a:ℝ) < b := ha
  have hc' : (b:ℝ) < c := hc
  let t : ℝ≥0 := ⟨((b:ℝ)-a)/Q,by exact (div_pos (sub_pos.mpr ha') hQ).le⟩
  let r : ℝ≥0 := ⟨((c:ℝ)-a)/Q,by exact (div_pos (sub_pos.mpr (ha'.trans hc')) hQ).le⟩
  have ht0 : (0:ℝ) < t := div_pos (sub_pos.mpr ha') hQ
  have htr : (t:ℝ) < r := div_lt_div_of_pos_right (sub_lt_sub_right hc' _) hQ
  have ht : (b:ℝ)-a=Q*t := (mul_div_cancel₀ _ hQ.ne').symm
  have hr : (c:ℝ)-a=Q*r := (mul_div_cancel₀ _ hQ.ne').symm
  have hQ' : Q*γ=γ+a := by unfold Q;field_simp
  have hd : Q*(γ+t)=γ+b := by rw [mul_add,hQ',←ht];ring
  have hx : γ/(γ+t)=h*Q := by
    rw [hh,←hd];field_simp
  have h1 : tilt h b a = tilt (γ/(γ+t)) t 0 := by
    rw [tilt,tilt,hx,NNReal.coe_zero];linear_combination -h*ht
  have h2 : tilt h b c = tilt (γ/(γ+t)) t r := by
    rw [tilt,tilt,hx];linear_combination h*hr-h*ht
  refine ⟨r,t,ht0,htr,hr,?_,h1,h2,?_⟩
  · obtain ⟨hl,_,_,hu⟩ := root_parameters hg hg' hb hh
    have hu1 := tilt_pos hl hu a
    have hu2 := tilt_pos hl hu c
    rw [centred,centred] at he
    field_simp at he
    rw [←h2,eq_div_iff (ht0.trans htr).ne']
    apply mul_left_cancel₀ hQ.ne'
    unfold tilt at he ⊢
    rw [mul_left_comm _ (1/2:ℝ),←hr,←mul_assoc,←ht]
    linarith only [he]
  rw [←Real.log_mul hQ.ne' (by positivity)]
  congr 1
  field_simp
  linarith only [hd]
end ManovaMoments
