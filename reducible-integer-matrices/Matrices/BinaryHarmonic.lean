module

public import Matrices.BinaryAngularLimit

@[expose] public section

namespace Matrices
open Real MeasureTheory Set Submodule Module Metric Filter
open scoped ENNReal Topology
noncomputable section

theorem binary_kernel_integrable (n : ℕ) {a X : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => (n:ℝ) / t^(n+1)) (Icc a X) := by
  apply ContinuousOn.integrableOn_Icc
  exact continuousOn_const.div (continuousOn_id.pow _) fun t ht => (pow_pos (ha.trans_le ht.1) _).ne'

theorem binary_kernel_integral {n : ℕ} (hn : 0 < n) {a X : ℝ} (ha : 0 < a) (hx : a ≤ X) :
    (∫ t in Icc a X, (n:ℝ) / t^(n+1)) = 1/a^n - 1/X^n := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hx,
    show (1:ℝ)/a^n - 1/X^n = -(1/X^n) - -(1/a^n) by ring]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr (binary_kernel_integrable n ha))
  intro t ht
  rw [uIcc_of_le hx] at ht
  have hp := ha.trans_le ht.1
  have hh := ((hasDerivAt_pow n t).inv (pow_pos hp _).ne').neg
  convert hh using 1
  · funext y; simp
  · field_simp
    rw [← pow_add,← pow_mul]
    congr 2
    omega

variable {n : ℕ}

def harmonicPlanes (w : Submodule ℚ (Fin n → ℚ) → ℝ) (X : ℝ) :=
  ∑ W ∈ rationalPlanes n X, w W.val / rationalHeight W.val^n

theorem binary_partial_sum (hn : 0 < n) (w : Submodule ℚ (Fin n → ℚ) → ℝ)
    {X : ℝ} (hx : 1 ≤ X) :
    let f := fun t => (n:ℝ) * normalizedSum n (primitiveWeight w) t / t
    IntervalIntegrable f volume 1 X ∧
    (∫ t in (1:ℝ)..X, f t) = harmonicPlanes w X - normalizedSum n (primitiveWeight w) X := by
  classical
  intro f
  let g := fun (W : RationalPlane n) => (Ici (rationalHeight W.val)).indicator
    (fun t : ℝ => w W.val * ((n:ℝ)/t^(n+1)))
  have hi (W : RationalPlane n) (_ : W ∈ rationalPlanes n X) :
      Integrable (g W) (volume.restrict (Icc 1 X)) :=
    ((binary_kernel_integrable n zero_lt_one).const_mul (w W.val)).indicator measurableSet_Ici
  have he : f =ᵐ[volume.restrict (Icc 1 X)] (fun t => ∑ W ∈ rationalPlanes n X, g W t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hh : rationalPlanes n t = (rationalPlanes n X).filter (fun W => rationalHeight W.val ≤ t) := by
      ext W
      simp only [mem_rationalPlanes,Finset.mem_filter]
      exact ⟨fun h => ⟨h.trans ht.2,h⟩,And.right⟩
    simp only [f,normalizedSum,primitiveWeight,hh,Finset.sum_filter,g,Set.indicator,mem_Ici,
      Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro W _
    split <;> simp [pow_succ,div_eq_mul_inv]; ring
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx,
    intervalIntegral.integral_of_le hx,← integral_Icc_eq_integral_Ioc]
  refine ⟨(integrable_finsetSum _ hi).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_finsetSum _ hi,harmonicPlanes,normalizedSum,primitiveWeight,
    Finset.sum_div,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro W hW
  have hp := one_le_rationalHeight W.val
  have ht : Icc 1 X ∩ Ici (rationalHeight W.val) = Icc (rationalHeight W.val) X := by
    ext t
    simp only [mem_inter_iff,mem_Icc,mem_Ici]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hp.trans h.1,h.2⟩,h.1⟩⟩
  unfold g
  rw [setIntegral_indicator measurableSet_Ici,ht,integral_const_mul,
    binary_kernel_integral hn (zero_lt_one.trans_le hp) (mem_rationalPlanes.mp hW)]
  ring

end
end Matrices

namespace Matrices
open Real MeasureTheory Set Submodule Module Metric Filter
open scoped ENNReal Topology
noncomputable section

theorem log_mean_limit {f : ℝ → ℝ} {a : ℝ} (hf : Tendsto f atTop (𝓝 a))
    (hi : ∀ X ≥ 1, IntervalIntegrable (fun t => f t / t) volume 1 X) :
    Tendsto (fun X => (∫ t in (1:ℝ)..X, f t / t) / log X) atTop (𝓝 a) := by
  let F := fun X => ∫ t in (1:ℝ)..X, f t / t
  have hh (c R : ℝ) :
      Tendsto (fun X => (F R + c * (log X - log R)) / log X) atTop (𝓝 c) := by
    have ht : Tendsto (fun X => (F R - c * log R) / log X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_atTop
    have hu := ht.add_const c
    rw [zero_add] at hu
    apply hu.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with X hx
    field_simp [(log_pos hx).ne']
    ring
  have he (c : ℝ) {R X : ℝ} (hr : 1 ≤ R) (hx : R ≤ X) :
      IntervalIntegrable (fun t : ℝ => c/t) volume R X ∧
      (∫ t in R..X, c/t) = c * (log X-log R) := by
    have hp := zero_lt_one.trans_le hr
    constructor
    · apply (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
      apply ContinuousOn.integrableOn_Icc
      exact continuousOn_const.div continuousOn_id (fun _ h => (hp.trans_le h.1).ne')
    · simp only [div_eq_mul_inv]
      rw [intervalIntegral.integral_const_mul,integral_inv_of_pos hp (hp.trans_le hx),
        log_div (hp.trans_le hx).ne' hp.ne']
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨c,hb,hc⟩ := exists_between hb
    obtain ⟨R,hr⟩ := eventually_atTop.1 (hf.eventually (lt_mem_nhds hc))
    let S := max 1 R
    have hs : 1 ≤ S := le_max_left _ _
    filter_upwards [eventually_ge_atTop S,eventually_gt_atTop 1,
      (hh c S).eventually (lt_mem_nhds hb)] with X hx hx' h
    refine h.trans_le (div_le_div_of_nonneg_right ?_ (log_pos hx').le)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi S hs)
      ((hi S hs).symm.trans (hi X hx'.le)),← (he c hs hx).2]
    exact add_le_add le_rfl (intervalIntegral.integral_mono_on hx (he c hs hx).1
      ((hi S hs).symm.trans (hi X hx'.le)) fun t ht =>
        div_le_div_of_nonneg_right (hr t ((le_max_right _ _).trans ht.1)).le
          (zero_le_one.trans (hs.trans ht.1)))
  · intro b hb
    obtain ⟨c,hc,hb⟩ := exists_between hb
    obtain ⟨R,hr⟩ := eventually_atTop.1 (hf.eventually (gt_mem_nhds hc))
    let S := max 1 R
    have hs : 1 ≤ S := le_max_left _ _
    filter_upwards [eventually_ge_atTop S,eventually_gt_atTop 1,
      (hh c S).eventually (gt_mem_nhds hb)] with X hx hx' h
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (log_pos hx').le) h
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi S hs)
      ((hi S hs).symm.trans (hi X hx'.le)),← (he c hs hx).2]
    exact add_le_add le_rfl (intervalIntegral.integral_mono_on hx
      ((hi S hs).symm.trans (hi X hx'.le)) (he c hs hx).1 fun t ht =>
        div_le_div_of_nonneg_right (hr t ((le_max_right _ _).trans ht.1)).le
          (zero_le_one.trans (hs.trans ht.1)))

theorem harmonic_plane_asymptotic {n : ℕ} (hn : 2 < n) {M : ℝ} (hm : 0 ≤ M)
    (w : PlaneWeight n) (hw : ∀ W, 0 ≤ w W) (hb : ∀ W, |w W| ≤ M)
    (hc : ∀ p : PlanePair n, 0 < binaryArea p.1 p.2 → ContinuousAt (pairWeight w) p) :
    Tendsto (fun X => harmonicPlanes (ratWeight w) X / log X) atTop
      (𝓝 ((n:ℝ) * (planeConstant n * planeAverage w))) := by
  have ht := primitive_plane_asymptotic hn hm w hw hb hc
  have h := (log_mean_limit (ht.const_mul (n:ℝ)) (fun _ hx =>
    (binary_partial_sum (by omega) (ratWeight w) hx).1)).add (ht.div_atTop tendsto_log_atTop)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with X hx
  rw [(binary_partial_sum (by omega) (ratWeight w) hx).2,← add_div,sub_add_cancel]

end
end Matrices
