module

public import Proofs.PowerTangent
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

def proxy (γ y : ℝ) (x : ℝ≥0) : ℝ :=
  (γ-y)*x / (γ*(1-y)+(γ-y)*x)

theorem proxy_den {y : ℝ} (hg : 0 < γ) (hg' : γ < 1) (hy : y ≤ γ) (x : ℝ≥0) :
    0 < γ*(1-y)+(γ-y)*x :=
  add_pos_of_pos_of_nonneg (mul_pos hg (sub_pos.mpr (hy.trans_lt hg')))
    (mul_nonneg (sub_nonneg.mpr hy) x.2)

theorem proxy_bounded {y : ℝ} (hg : 0 < γ) (hg' : γ < 1) (hy : y ≤ γ) (x : ℝ≥0) :
    0 ≤ proxy γ y x ∧ ‖proxy γ y x‖ ≤ 1 := by
  have hd := proxy_den hg hg' hy x
  have he : 0 ≤ proxy γ y x := div_nonneg (mul_nonneg (sub_nonneg.mpr hy) x.2) hd.le
  refine ⟨he,?_⟩
  rw [Real.norm_eq_abs,abs_of_nonneg he,proxy,div_le_one hd]
  linarith [mul_pos hg (sub_pos.mpr (hy.trans_lt hg'))]

theorem proxy_integrable {y : ℝ} (hg : 0 < γ) (hg' : γ < 1) (hy : y ≤ γ) :
    Integrable (proxy γ y) μ :=
  Integrable.of_bound (by apply Measurable.aestronglyMeasurable;unfold proxy;fun_prop) 1
    (Filter.Eventually.of_forall fun x => (proxy_bounded hg hg' hy x).2)

theorem proxy_unique (hg : 0 < γ) (hg' : γ < 1) (hm : 0 < μ {x | 0 < x}) :
    ∃! y, 0 < y ∧ y < γ ∧ (∫ x, proxy γ y x ∂μ) = y := by
  let f (y : ℝ) := ∫ x, proxy γ y x ∂μ
  have hc : ContinuousOn f (Set.Icc 0 γ) := by
    refine continuousOn_of_dominated (bound:=fun _ => 1)
      (fun y hy => (proxy_integrable hg hg' hy.2).aestronglyMeasurable)
      (fun y hy => Filter.Eventually.of_forall fun x => (proxy_bounded hg hg' hy.2 x).2)
      (integrable_const _) (Filter.Eventually.of_forall fun x => ?_)
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun _ hy => (proxy_den hg hg' hy.2 x).ne')
  have hz : 0 < f 0 := by
    refine (integral_pos_iff_support_of_nonneg (fun x => (proxy_bounded hg hg' hg.le x).1)
      (proxy_integrable hg hg' hg.le)).mpr (lt_of_lt_of_le hm (measure_mono ?_))
    intro x hx
    have hh : (0:ℝ) < x := hx
    exact (div_pos (mul_pos (sub_pos.mpr hg) hh) (proxy_den hg hg' hg.le x)).ne'
  have hu : f γ = 0 := by simp [f,proxy]
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc hg.le
    (show ContinuousOn (fun a => a-f a) (Set.Icc 0 γ) from continuousOn_id.sub hc)
    (show 0 ∈ Set.Icc (0-f 0) (γ-f γ) from ⟨by linarith,by linarith⟩)
  have he : f y = y := (sub_eq_zero.mp hy').symm
  have hp := hy.1.lt_of_ne (by intro h;rw [←h] at he;linarith)
  have hq := hy.2.lt_of_ne (by intro h;rw [h] at he;linarith)
  have ha {a c : ℝ} (hac : a ≤ c) (hcg : c < γ) : f c ≤ f a := by
    apply integral_mono (proxy_integrable hg hg' hcg.le) (proxy_integrable hg hg' (hac.trans hcg.le))
    intro x
    rw [proxy,proxy,div_le_div_iff₀ (proxy_den hg hg' hcg.le x) (proxy_den hg hg' (hac.trans hcg.le) x)]
    have hv := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hac) (sub_nonneg.mpr hg'.le))
      hg.le) (show (0:ℝ) ≤ x from x.2)
    linarith only [hv]
  refine ⟨y,⟨hp,hq,he⟩,fun z hz' => ?_⟩
  have hz'' : f z = z := hz'.2.2
  rcases le_total y z with h|h
  · linarith [ha h hz'.2.1]
  linarith [ha h hq]

end ManovaMoments
