module

public import Matrices.ExactCell
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section


namespace Matrices
open MeasureTheory Module Filter
open scoped Topology ENNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Γ : AddSubgroup E} {s : Set E} (hs : ExactCell Γ s)

namespace ExactCell

def sample (R : ℝ) (x : E) : Γ := -(hs (R • x)).choose

theorem sample_mem (R : ℝ) (x : E) : R • x + -(hs.sample R x : E) ∈ s := by
  rw [sample,AddSubgroup.coe_neg,neg_neg,add_comm]
  exact (hs (R • x)).choose_spec.1

theorem sample_unique (R : ℝ) (x : E) (z : Γ) (h : R • x + -(z : E) ∈ s) :
    hs.sample R x = z := by
  have hh : -z = (hs (R • x)).choose :=
    (hs (R • x)).choose_spec.2 (-z) (by simpa only [AddSubgroup.coe_neg,add_comm] using h)
  rw [sample,← hh,neg_neg]

def step (w : E → ℝ) (R : ℝ) (x : E) := w (R⁻¹ • (hs.sample R x : E))

theorem sample_dist {B : ℝ} (hb : ∀ y ∈ s, ‖y‖ ≤ B) {R : ℝ} (hr : 0 < R) (x : E) :
    dist (R⁻¹ • (hs.sample R x : E)) x ≤ B/R := by
  have hh := hb _ (hs.sample_mem R x)
  rw [dist_comm,dist_eq_norm]
  have he : x - R⁻¹ • (hs.sample R x : E) =
      R⁻¹ • (R • x + -(hs.sample R x : E)) := by
    rw [smul_add,inv_smul_smul₀ hr.ne',smul_neg,sub_eq_add_neg]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hh (inv_pos.mpr hr).le

theorem step_tendsto {B : ℝ} (hb : ∀ y ∈ s, ‖y‖ ≤ B) {x : E} {w : E → ℝ}
    (hw : ContinuousAt w x) : Tendsto (fun R : ℝ => hs.step w R x) atTop (𝓝 (w x)) := by
  apply hw.tendsto.comp (f := fun R : ℝ => R⁻¹ • (hs.sample R x : E))
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ((eventually_gt_atTop 0).mono (fun R hR => hs.sample_dist hb hR x))
    (tendsto_const_nhds.div_atTop tendsto_id)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]

def tile (s : Set E) (R : ℝ) (z : E) := (R • ·) ⁻¹' ((· + -z) ⁻¹' s)

omit [FiniteDimensional ℝ E] in
theorem tile_measurable (hm : MeasurableSet s) (R : ℝ) (z : E) : MeasurableSet (tile s R z) :=
  (hm.preimage (measurable_id.add_const _)).preimage (measurable_id.const_smul _)

theorem tile_mass (hv : μ s = 1) {R : ℝ} (hr : 0 < R) (z : E) :
    μ (tile s R z) = ENNReal.ofReal ((R ^ finrank ℝ E)⁻¹) := by
  rw [tile,Measure.addHaar_preimage_smul μ hr.ne',measure_preimage_add_right,hv,mul_one,
    abs_of_pos (by positivity)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem step_sum (w : E → ℝ) (R : ℝ) (S : Finset E)
    (hi : ∀ z ∈ S, z ∈ Γ) (hc : ∀ z ∈ Γ, w (R⁻¹ • z) ≠ 0 → z ∈ S) :
    hs.step w R = fun x => ∑ z ∈ S, (tile s R z).indicator (fun _ => w (R⁻¹ • z)) x := by
  classical
  funext x
  rw [Finset.sum_eq_single (hs.sample R x : E)]
  · rw [Set.indicator_of_mem (show x ∈ tile s R _ from hs.sample_mem R x)]
    rfl
  · intro z hz hne
    apply Set.indicator_of_notMem
    intro hx
    exact hne (congrArg Subtype.val (hs.sample_unique R x ⟨z,hi z hz⟩ hx)).symm
  · intro hm
    rw [Set.indicator_of_mem (show x ∈ tile s R _ from hs.sample_mem R x)]
    exact not_ne_iff.mp (fun h => hm (hc _ (hs.sample R x).property h))

theorem step_integral (hm : MeasurableSet s) (hv : μ s = 1) (w : E → ℝ) {R : ℝ} (hr : 0 < R)
    (S : Finset E) (hi : ∀ z ∈ S, z ∈ Γ) (hc : ∀ z ∈ Γ, w (R⁻¹ • z) ≠ 0 → z ∈ S) :
    Integrable (hs.step w R) μ ∧ (∫ x, hs.step w R x ∂μ) =
      (∑ z ∈ S, w (R⁻¹ • z)) / R^(finrank ℝ E) := by
  rw [hs.step_sum w R S hi hc]
  have hh (z : E) (_ : z ∈ S) :
      Integrable ((tile s R z).indicator (fun _ => w (R⁻¹ • z))) μ := by
    rw [integrable_indicator_iff (tile_measurable hm _ _)]
    exact integrableOn_const (by rw [tile_mass hv hr]; exact ENNReal.ofReal_ne_top)
  refine ⟨integrable_finsetSum _ hh,?_⟩
  rw [integral_finsetSum _ hh,Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_indicator_const _ (tile_measurable hm _ _),measureReal_def,tile_mass hv hr,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul,div_eq_inv_mul]

include hs in
theorem riemann_sum (hm : MeasurableSet s) (hv : μ s = 1) (hb : Bornology.IsBounded s)
    (w : E → ℝ) (hw : ∀ᵐ x ∂μ, ContinuousAt w x)
    {C M : ℝ} (hc : 0 ≤ C) (hwc : ∀ x, |w x| ≤ C)
    (hwm : ∀ x, w x ≠ 0 → ‖x‖ ≤ M)
    (S : ℝ → Finset E) (hi : ∀ R ≥ 1, ∀ z ∈ S R, z ∈ Γ)
    (hz : ∀ R ≥ 1, ∀ z ∈ Γ, w (R⁻¹ • z) ≠ 0 → z ∈ S R) :
    Tendsto (fun R : ℝ => (∑ z ∈ S R, w (R⁻¹ • z)) / R^(finrank ℝ E))
      atTop (𝓝 (∫ x, w x ∂μ)) := by
  obtain ⟨B,hB⟩ := hb.exists_norm_le
  have hh (R : ℝ) (hR : 1 ≤ R) := hs.step_integral hm hv w (zero_lt_one.trans_le hR)
    (S R) (hi R hR) (hz R hR)
  refine Tendsto.congr' ((eventually_ge_atTop (1:ℝ)).mono (fun R hR => (hh R hR).2))
    (tendsto_integral_filter_of_dominated_convergence
      (F := hs.step w) (μ := μ) ((Metric.closedBall (0:E) (M+B)).indicator (fun _ => C))
      ((eventually_ge_atTop 1).mono (fun R hR => (hh R hR).1.aestronglyMeasurable)) ?_ ?_
      (hw.mono (fun _ hx => hs.step_tendsto hB hx)))
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
    apply Eventually.of_forall
    intro x
    by_cases hn : hs.step w R x = 0
    · rw [hn,norm_zero]
      exact Set.indicator_nonneg (fun _ _ => hc) _
    · have h₁ := hwm _ hn
      have h₂ := hs.sample_dist hB (zero_lt_one.trans_le hR) x
      have h₃ := (norm_sub_norm_le x (R⁻¹ • (hs.sample R x : E)))
      rw [dist_comm,dist_eq_norm] at h₂
      have h₄ : 0 ≤ B := (norm_nonneg _).trans (hB _ (hs.sample_mem R x))
      have hx : x ∈ Metric.closedBall (0:E) (M+B) := by
        rw [Metric.mem_closedBall,dist_zero_right]
        linarith [div_le_self h₄ hR]
      rw [Set.indicator_of_mem hx,Real.norm_eq_abs]
      exact hwc _
  · have := FiniteDimensional.proper ℝ E
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const (measure_closedBall_lt_top.ne)

end ExactCell
end
end Matrices
