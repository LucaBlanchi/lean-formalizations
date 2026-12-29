module

public import Proofs.LawIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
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

theorem sigma_diff {F D : ℝ → ℝ → ℝ} {a L : ℝ} (ha : a < ρ)
    (hc : ∀ t, a < t → ContinuousOn (F t) (Icc 0 1))
    (hd : ContinuousOn (D ρ) (Icc 0 1))
    (hL : ∀ t, a < t → ∀ x ∈ Icc (0:ℝ) 1, ‖D t x‖ ≤ L)
    (hD : ∀ t, a < t → ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt (fun z => F z x) (D t x) t) :
    HasDerivAt (fun z => sigmaLaw γ p (F z)) (sigmaLaw γ p (D ρ)) ρ := by
  let μ := MeasureTheory.volume.restrict (bulk γ p)
  have he : ∀ᵐ x ∂μ, x∈bulk γ p := ae_restrict_mem measurableSet_Ioo
  have hw : Integrable (weight γ p) μ := h.weight_eval.1
  have hh : HasDerivAt (fun t => ∫ x, weight γ p x * F t x ∂μ) (∫ x, weight γ p x * D ρ x ∂μ) ρ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ:=μ) (F:=fun t x => weight γ p x * F t x) (F':=fun t x => weight γ p x * D t x)
      (isOpen_Ioi.mem_nhds ha) ?_ (h.integrable (hc ρ ha)) ?_ ?_ (hw.norm.mul_const L) ?_).2
    · exact Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ha) fun t ht =>
        Integrable.aestronglyMeasurable (h.integrable (hc t ht))
    · exact Integrable.aestronglyMeasurable (h.integrable hd)
    · exact he.mono fun x hx t ht => by
        rw [norm_mul];exact mul_le_mul_of_nonneg_left
          (hL t ht x ⟨(h.bounds hx).1.le,(h.bounds hx).2.le⟩) (norm_nonneg _)
    · exact he.mono fun x hx t ht =>
        (hD t ht x ⟨(h.bounds hx).1.le,(h.bounds hx).2.le⟩).const_mul _
  exact ((((hD ρ ha 0 (left_mem_Icc.mpr zero_le_one)).const_mul (max (p-γ) 0)).add
    ((hD ρ ha 1 (right_mem_Icc.mpr zero_le_one)).const_mul (max (p+γ-1) 0))).add
      (hh.div_const (2*π))).div_const p

theorem sigma_log_deriv (hr : 0 ≤ ρ) :
    HasDerivAt (fun t => sigmaLaw γ p (fun x => Real.log (1+t*(x/γ))))
      (sigmaLaw γ p (fun x => x/(γ+ρ*x))) ρ := by
  have hg := h.hg
  have hs (t : ℝ) (ht : -γ/2 < t) (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : γ/2 ≤ γ+t*x := by
    nlinarith [hx.1,hx.2]
  have hl (t : ℝ) (ht : -γ/2 < t) (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
      0 < 1+t*(x/γ) := by
    rw [show 1+t*(x/γ)=(γ+t*x)/γ by field_simp]
    exact div_pos (by linarith [hs t ht x hx]) hg
  refine h.sigma_diff (F:=fun t x => Real.log (1+t*(x/γ))) (D:=fun t x => x/(γ+t*x))
    (L:=2/γ) (by linarith : -γ/2 < ρ) ?_ ?_ ?_ ?_
  · intro t ht
    exact ContinuousOn.log (by fun_prop) fun x hx => (hl t ht x hx).ne'
  · exact continuousOn_id.div (by fun_prop) fun x hx => by have := hx.1;positivity
  · intro t ht x hx
    have hu := hs t ht x hx
    have hv : 0 < γ+t*x := by linarith
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg hx.1 hv.le),div_le_div_iff₀ hv hg]
    nlinarith [hx.2]
  · intro t ht x hx
    have hv : 0 < γ+t*x := by linarith [hs t ht x hx]
    have hu := hl t ht x hx
    convert (((hasDerivAt_id' t).mul_const (x/γ)).const_add (1:ℝ)).log hu.ne' using 1
    field_simp

theorem sigma_log (hr : 0 < ρ) (hb : Benchmark γ p ρ e) :
    sigmaLaw γ p (fun x => Real.log (1+ρ*(x/γ))) = logLaw γ p e := by
  let L (t : ℝ) := sigmaLaw γ p (fun x => Real.log (1+t*(x/γ)))
  let dL (t : ℝ) := sigmaLaw γ p (fun x => x/(γ+t*x))
  let a (x : ℝ) := logLaw γ p x - L (snr γ p x)
  let d (x : ℝ) := logSlope γ p x - dL (snr γ p x)*snrSlope γ p x
  have hh (x : ℝ) (hx : x ∈ Set.Icc 0 e) :
      x < 1 ∧ p*x < γ ∧ 0 < 1-p*x/γ ∧ 0 < 1-p*x := by
    have hu := hx.2.trans_lt hb.2.1
    have hv := (mul_le_mul_of_nonneg_left hx.2 h.hp.le).trans_lt hb.2.2.1
    exact ⟨hu,hv,sub_pos.mpr ((div_lt_one h.hg).mpr hv),sub_pos.mpr (by nlinarith [h.hr])⟩
  have hd (x : ℝ) (hx : x ∈ Set.Icc 0 e) : HasDerivAt a (d x) x := by
    obtain ⟨h1,_,h2,h3⟩ := hh _ hx
    have hs : 0 ≤ snr γ p x :=
      div_nonneg (mul_nonneg hx.1 h3.le) (mul_nonneg h2.le (sub_pos.mpr h1).le)
    exact (log_deriv h.hg h.hp h1 h2 h3).sub ((h.sigma_log_deriv hs).comp x (snr_deriv h1 h2))
  have he : 0 < e := by
    rcases hb.1.eq_or_lt with he|he
    · have hq := hb.2.2.2
      rw [←he] at hq;simp at hq;linarith
    exact he
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope a d he
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x hx => hd x (Ioo_subset_Icc_self hx))
  obtain ⟨h1,hg',h2,h3⟩ := hh _ (Ioo_subset_Icc_self hx)
  have hs : 0 < snr γ p x :=
    div_pos (mul_pos hx.1 h3) (mul_pos h2 (sub_pos.mpr h1))
  have hb' : Benchmark γ p (snr γ p x) x :=
    ⟨hx.1.le,h1,hg',by rw [snr,mul_assoc,div_mul_cancel₀ _ (mul_pos h2 (sub_pos.mpr h1)).ne']⟩
  have hv : snr γ p x * dL (snr γ p x) = x := by
    unfold dL;rw [←sigma_mul];refine Eq.trans ?_ (h.sigma_gain hs hb')
    simp only [←mul_div_assoc]
  have hz : d x = 0 := by
    unfold d
    apply mul_left_cancel₀ hs.ne'
    rw [mul_sub,←mul_assoc _ (dL _),hv,mul_zero]
    linarith [log_identity h.hg h1 h2 h3]
  have he' : snr γ p e = ρ := by
    have h2 := (hh e (Set.right_mem_Icc.mpr hb.1)).2.2.1
    rw [snr,hb.2.2.2,mul_assoc,mul_div_cancel_right₀ _ (mul_pos h2 (sub_pos.mpr hb.2.1)).ne']
  have h0 : L 0 = 0 := by simp [L,sigmaLaw]
  unfold a at hx';rw [hz,eq_div_iff (sub_pos.mpr he).ne',zero_mul,he',
    show snr γ p 0 = 0 by simp [snr],h0,show logLaw γ p 0 = 0 by simp [logLaw]] at hx'
  change L ρ = _
  linarith

end Interior
end ManovaMoments
