module

public import Matrices.PlaneSectionLimit

@[expose] public section


namespace Matrices
open Real Filter
open scoped Topology
noncomputable section

theorem log_rpow_scale {C x : ℝ} (hc : 0 < C) :
    Tendsto (fun T => log (C*T^x)/log T) atTop (𝓝 x) := by
  have hh : Tendsto (fun T => log C/log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have hh' := hh.add_const x
  rw [zero_add] at hh'
  apply hh'.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
  have hp := zero_lt_one.trans ht
  rw [log_mul hc.ne' (rpow_pos_of_pos hp x).ne',log_rpow hp]
  field_simp [(log_pos ht).ne']

theorem harmonic_section_scaled {n : ℕ} (hn : 2 < n) {l : Fin n → Fin 2} {i j : Fin n} (hij : i ≠ j)
    (hl : {k | l k = 0} = {i,j}) (b : Body) {C x : ℝ} (hc : 0 < C) (hx : 0 < x) :
    Tendsto (fun T => harmonicPlanes (ratWeight (sectionVolume l b)) (C*T^x) / log T) atTop
      (𝓝 (((n:ℝ) * (planeConstant n * planeAverage (sectionVolume l b))) * x)) := by
  have ht : Tendsto (fun T => C*T^x) atTop atTop :=
    (tendsto_rpow_atTop hx).const_mul_atTop hc
  have h := (harmonic_section_limit hn hij hl b).comp ht
  apply (h.mul (log_rpow_scale (x := x) hc)).congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 1)] with T hT
  simp only [Function.comp_apply]
  rw [div_mul_div_cancel₀ (log_pos hT).ne']

private theorem inside_unit {p : ℝ → Prop} (hp : ∀ᶠ ε in 𝓝 0, p ε) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ p ε := by
  have hh : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  exact (hh.and (((eventually_lt_nhds zero_lt_one).and hp).filter_mono nhdsWithin_le_nhds)).exists

theorem incidence_squeeze (d : ℕ) {l C K : ℝ} (hl : 0 < l) (hc : 0 < C)
    (I : ℝ → ℝ → ℝ) (J : ℝ → ℝ) (hi : ∀ T, Monotone (I T))
    (hj : ∀ x : ℝ, 0 < x → Tendsto (fun T => J (C*T^x)/log T) atTop (𝓝 (K*x)))
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ D : ℝ, ∀ x : ℝ, 0 < x → x < l → ∀ᶠ T in atTop,
      (1-ε)^(d+1)*(J (C*T^x) - ε*log (C*T^x)) ≤ I T (C*T^x)/T^d ∧
      I T (C*T^x)/T^d ≤ ε*log T+(1+ε)^d * J (C*T^x) ∧
      I T (C*T^l)/T^d ≤ ε*log T+(1+ε)^d * J (C*T^x)+D*(J (C*T^l)-J (C*T^x)))
    {x : ℝ} (hx : 0<x) (hxl : x≤l) :
    Tendsto (fun T => I T (C*T^x)/(T^d*log T)) atTop (𝓝 (K*x)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hc₁ : ContinuousAt (fun ε : ℝ =>
        (1-ε)^(d+1)*(K*((1-ε)*x)-ε*((1-ε)*x))) 0 := by fun_prop
    obtain ⟨ε,hε,hε',h₁⟩ := inside_unit (hc₁.tendsto.eventually
      (lt_mem_nhds (a := a) (by simpa using ha)))
    obtain ⟨_,h₂⟩ := h ε hε hε'
    let y := (1-ε)*x
    have hy : 0 < y := mul_pos (sub_pos.mpr hε') hx
    have hyx : y < x := by unfold y; nlinarith
    have ht := ((hj y hy).sub ((log_rpow_scale (x := y) hc).const_mul ε)).const_mul ((1-ε)^(d+1))
    have ha' : a < (1-ε)^(d+1)*(K*y-ε*y) := h₁
    filter_upwards [ht.eventually (lt_mem_nhds ha'),h₂ y hy (hyx.trans_le hxl),
      eventually_gt_atTop (1:ℝ)] with T hT hbound hpos
    have hp := zero_lt_one.trans hpos
    have hu := hi T (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hpos.le hyx.le) hc.le)
    have he := div_le_div_of_nonneg_right
      (hbound.1.trans (div_le_div_of_nonneg_right hu (pow_pos hp d).le)) (log_pos hpos).le
    rw [div_div] at he
    apply hT.trans_le
    convert he using 1
    · ring
  · intro a ha
    have hc₁ : ContinuousAt (fun ε : ℝ => ε+(1+ε)^d*(K*x)) 0 := by fun_prop
    obtain ⟨ε,hε,hε',h₁⟩ := inside_unit (hc₁.tendsto.eventually
      (gt_mem_nhds (a := a) (by simpa using ha)))
    have ha' : ε + (1+ε)^d*(K*x) < a := h₁
    obtain ⟨D,h₂⟩ := h ε hε hε'
    have hlim (y : ℝ) (hy : 0 < y) := ((hj y hy).const_mul ((1+ε)^d)).const_add ε
    rcases hxl.eq_or_lt with rfl|hlt
    · have hc₂ : ContinuousAt (fun δ : ℝ =>
          ε+(1+ε)^d*(K*((1-δ)*x))+D*(K*x-K*((1-δ)*x))) 0 := by fun_prop
      obtain ⟨δ,hδ,hδ',h₃⟩ := inside_unit (hc₂.tendsto.eventually
        (gt_mem_nhds (a := a) (by simpa using ha')))
      let y := (1-δ)*x
      have hy : 0 < y := mul_pos (sub_pos.mpr hδ') hx
      have hyx : y < x := by unfold y; nlinarith
      have ht := (hlim y hy).add (((hj x hx).sub (hj y hy)).const_mul D)
      have ha'' : ε+(1+ε)^d*(K*y)+D*(K*x-K*y) < a := h₃
      filter_upwards [ht.eventually (gt_mem_nhds ha''),h₂ y hy hyx,
        eventually_gt_atTop (1:ℝ)] with T hT hbound hpos
      have he := div_le_div_of_nonneg_right hbound.2.2 (log_pos hpos).le
      apply lt_of_le_of_lt _ hT
      rw [div_div] at he
      convert he using 1
      field_simp [(log_pos hpos).ne']
    · filter_upwards [(hlim x hx).eventually (gt_mem_nhds ha'),h₂ x hx hlt,
        eventually_gt_atTop (1:ℝ)] with T hT hbound hpos
      have he := div_le_div_of_nonneg_right hbound.2.1 (log_pos hpos).le
      apply lt_of_le_of_lt _ hT
      rw [div_div] at he
      convert he using 1
      field_simp [(log_pos hpos).ne']

end
end Matrices
