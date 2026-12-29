module

public import Proofs.ShiftTopology
public import Proofs.Mean
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

@[expose] public section

namespace ZeroSeminorm.Encoding

open MeasureTheory
noncomputable section

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (m : Mean)

theorem mean_nonneg (u : ℤ → ℝ) (M : ℝ) (hu : ∀ i, 0 ≤ u i) (hM : ∀ i, ‖u i‖ ≤ M) :
    0 ≤ m.avg u := by
  let v : ℤ → ℝ := fun _ => M
  have H := m.contract (u-v) M (fun i => by
    change |u i-M| ≤ M
    have := (abs_le.mp (hM i)).2
    exact abs_le.mpr ⟨by linarith [hu i],by linarith [hu i]⟩)
  rw [map_sub,show m.avg v = M from m.const _,Real.norm_eq_abs] at H
  linarith [(abs_le.mp H).1]

def statistics (x : ℤ → X) : CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ where
  toFun f := m.avg (fun k => f (x k))
  map_add' f g := map_add m.avg (fun k => f (x k)) (fun k => g (x k))
  map_smul' c f := map_smul m.avg c (fun k => f (x k))
  monotone' f g h := by
    apply sub_nonneg.mp
    change 0 ≤ m.avg (fun k => g (x k)) - m.avg (fun k => f (x k))
    rw [← map_sub]
    obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn
      (g.continuous.sub f.continuous).continuousOn
    exact mean_nonneg m _ M (fun k => sub_nonneg.mpr (h _)) (fun k => hM (x k) trivial)

def empirical (x : ℤ → X) := RealRMK.rieszMeasure (statistics m x)

theorem integral_empirical (x : ℤ → X) {f : X → ℝ} (hf : Continuous f) :
    ∫ t, f t ∂(empirical m x) = m.avg (fun k => f (x k)) :=
  RealRMK.integral_rieszMeasure (statistics m x)
    ⟨⟨f,hf⟩,HasCompactSupport.of_compactSpace f⟩

theorem empirical_probability (x : ℤ → X) : IsProbabilityMeasure (empirical m x) := by
  have h := integral_empirical m x (continuous_const (y:=(1:ℝ)))
  rw [integral_const,smul_eq_mul,mul_one,m.const] at h
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h⟩

theorem empirical_invariant [HasOuterApproxClosed X] (x : ℤ → X) {T : X → X} (hT : Continuous T)
    (hx : ∀ k : ℤ, T (x k) = x (k+1)) :
    MeasurePreserving T (empirical m x) (empirical m x) := by
  let _ := empirical_probability m x
  refine ⟨hT.measurable,?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hT.aemeasurable f.continuous.aestronglyMeasurable,
    integral_empirical m x f.continuous]
  have H := integral_empirical m x (f.continuous.comp hT)
  simp only [Function.comp_apply,hx] at H
  rw [H]
  simpa only [sub_neg_eq_add] using
    m.invariant (fun k => f (x k)) ‖f‖ (fun k => f.norm_coe_le_norm _) (-1)

end
end ZeroSeminorm.Encoding
