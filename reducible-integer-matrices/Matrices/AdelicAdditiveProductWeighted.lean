module

public import Matrices.AdelicAdditiveProductIntegral
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

namespace Matrices
open MeasureTheory
open scoped ENNReal Classical
noncomputable section

theorem additive_weighted_pi {ι A B : Type*} [Fintype ι] [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SigmaFinite μ] [SigmaFinite ν]
    {e : A → B} {w : A → ℝ≥0∞} (he : Measurable e) (hw : Measurable w)
    (hh : ∀ f : B → ℝ≥0∞, Measurable f → (∫⁻ x, w x * f (e x) ∂μ) = ∫⁻ y, f y ∂ν) :
    MeasurePreserving (fun x : ι → A => fun i => e (x i))
      ((Measure.pi (fun _ => μ)).withDensity (fun x => ∏ i, w (x i)))
      (Measure.pi (fun _ => ν)) := by
  have hm : Measurable (fun x : ι → A => fun i => e (x i)) :=
    Measurable.of_eval (fun i => he.comp (measurable_pi_apply i))
  refine ⟨hm,?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  have hS := MeasurableSet.univ_pi hs
  rw [Measure.map_apply hm hS,withDensity_apply _ (hm hS),← lintegral_indicator (hm hS)]
  let F (i : ι) (x : A) := w x * (s i).indicator (fun _ => (1:ℝ≥0∞)) (e x)
  have heq : ∀ x : ι → A,
      ((fun y : ι → A => fun i => e (y i)) ⁻¹' Set.pi Set.univ s).indicator
        (fun y => ∏ i, w (y i)) x = ∏ i, F i (x i) := by
    intro x
    by_cases h : ∀ i, e (x i) ∈ s i
    · rw [Set.indicator_of_mem (show x ∈ ((fun y : ι → A => fun i => e (y i)) ⁻¹' Set.pi Set.univ s) from fun i _ => h i)]
      simp [F,h]
    · obtain ⟨i,hi⟩ := not_forall.mp h
      rw [Set.indicator_of_notMem (show x ∉ ((fun y : ι → A => fun i => e (y i)) ⁻¹' Set.pi Set.univ s) from fun hx => hi (hx i (Set.mem_univ _)))]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [F,hi])).symm
  have hfm (i : ι) : Measurable (F i) :=
    hw.mul ((measurable_const.indicator (hs i)).comp he)
  simp_rw [heq]
  rw [additive_lintegral_pi F hfm]
  apply Finset.prod_congr rfl
  intro i _
  unfold F
  rw [hh _ (measurable_const.indicator (hs i))]
  exact lintegral_indicator_one (hs i)

end
end Matrices
