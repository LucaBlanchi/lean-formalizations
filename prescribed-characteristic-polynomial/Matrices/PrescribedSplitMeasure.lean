module

public import Matrices.LIntegralFiniteProduct

@[expose] public section

namespace Matrices.Prescribed
open MeasureTheory Set
open scoped ENNReal
noncomputable section

variable {ι : Type} [Fintype ι] {X Y Z : ι → Type}
  [∀ i,MeasurableSpace (X i)] [∀ i,MeasurableSpace (Y i)] [∀ i,MeasurableSpace (Z i)]
  {μ : ∀ i,Measure (X i)} {ν : ∀ i,Measure (Y i)} {ρ : ∀ i,Measure (Z i)}
  [∀ i,SigmaFinite (μ i)] [∀ i,SigmaFinite (ν i)] [∀ i,SigmaFinite (ρ i)]
  {f : ∀ i,X i × Y i → Z i} {w : ∀ i,X i × Y i → ℝ≥0∞}

theorem split_preserving (hf : ∀ i,Measurable (f i)) (hw : ∀ i,Measurable (w i))
    (h : ∀ i,MeasurePreserving (f i) (((μ i).prod (ν i)).withDensity (w i)) (ρ i)) :
    MeasurePreserving
      (fun p : (∀ i,X i) × (∀ i,Y i) => fun i => f i (p.1 i,p.2 i))
      (((Measure.pi μ).prod (Measure.pi ν)).withDensity
        (fun p => ∏ i,w i (p.1 i,p.2 i))) (Measure.pi ρ) := by
  classical
  have hp (i) : Measurable (fun p : (∀ i,X i) × (∀ i,Y i) => (p.1 i,p.2 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  have he : Measurable (fun p : (∀ i,X i) × (∀ i,Y i) => fun i => f i (p.1 i,p.2 i)) :=
    Measurable.of_eval fun i => (hf i).comp (hp i)
  refine ⟨he,(Measure.pi_eq (fun s hs => ?_)).symm⟩
  let a (i) := f i ⁻¹' s i
  let g (i) := (a i).indicator (w i)
  have hg (i) : Measurable (g i) := (hw i).indicator ((hs i).preimage (hf i))
  have hr (i) : ρ i (s i) = ∫⁻ x,∫⁻ y,g i (x,y) ∂ν i ∂μ i := by
    rw [← (h i).map_eq,Measure.map_apply (hf i) (hs i),
      withDensity_apply _ ((hs i).preimage (hf i)),← lintegral_indicator ((hs i).preimage (hf i))]
    exact lintegral_prod _ (hg i).aemeasurable
  have H := MeasurableSet.univ_pi hs
  rw [Measure.map_apply he H,withDensity_apply _ (H.preimage he),← lintegral_indicator (H.preimage he)]
  let J := fun p : (∀ i,X i) × (∀ i,Y i) => ∏ i,g i (p.1 i,p.2 i)
  have hJ : Measurable J := Finset.measurable_prod _ fun i _ => (hg i).comp (hp i)
  have hh :
      ((fun p : (∀ i,X i) × (∀ i,Y i) => fun i => f i (p.1 i,p.2 i)) ⁻¹' univ.pi s).indicator
        (fun p => ∏ i,w i (p.1 i,p.2 i)) = J := by
    funext p
    let D := (fun p : (∀ i,X i) × (∀ i,Y i) => fun i => f i (p.1 i,p.2 i)) ⁻¹' univ.pi s
    by_cases h : ∀ i,(p.1 i,p.2 i) ∈ a i
    · rw [indicator_of_mem (show p ∈ D from fun i _ => h i)]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (h i) (w i)).symm
    push Not at h
    obtain ⟨i,hi⟩ := h
    rw [indicator_of_notMem (show p ∉ D from fun hp => hi (hp i (mem_univ i)))]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi (w i))).symm
  rw [hh,lintegral_prod _ hJ.aemeasurable]
  simp_rw [hr]
  rw [← lintegral_finite_prod (μ:=μ) (fun i x => ∫⁻ y,g i (x,y) ∂ν i)
    (fun i => (hg i).lintegral_prod_right')]
  apply lintegral_congr
  intro x
  exact lintegral_finite_prod (μ:=ν) (fun i y => g i (x i,y)) (fun i =>
    (hg i).comp (measurable_const.prodMk measurable_id))

end
end Matrices.Prescribed
