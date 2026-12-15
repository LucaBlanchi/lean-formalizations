module

public import Matrices.ExactCell
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace Matrices
open MeasureTheory
open scoped ENNReal
noncomputable section

variable {E F : Type*} [AddCommGroup E] [AddCommGroup F] [MeasurableSpace E] [MeasurableSpace F]
    [MeasurableAdd₂ E] [MeasurableAdd₂ F] {Γ : AddSubgroup E} {Λ : AddSubgroup F}
    [Countable Γ] [Countable Λ] {D : Set E} {U : Set F} {μ : Measure E} {ν : Measure F}
    [μ.IsAddLeftInvariant] [ν.IsAddLeftInvariant]

theorem ExactCell.translate_integral (hD : ExactCell Γ D) (hm : MeasurableSet D)
    {f : E → ℝ≥0∞} (h : ∀ a : Γ, ∀ x, f (a.val + x) = f x) (t : E) :
    (∫⁻ x in D, f (t + x) ∂μ) = ∫⁻ x in D, f x ∂μ := by
  let V := (fun x => -t+x) ⁻¹' D
  have hV : ExactCell Γ V := by
    intro x
    obtain ⟨a,ha,hu⟩ := hD (-t+x)
    exact ⟨a,by simpa [V,add_left_comm] using ha,fun b hb => hu b (by simpa [V,add_left_comm] using hb)⟩
  have hv : MeasurableSet V := measurable_const_add _ hm
  rw [← (exactCell_fundamental hV hv μ).setLIntegral_eq (exactCell_fundamental hD hm μ) f h,
    ← lintegral_indicator hm,← lintegral_indicator hv,← lintegral_add_left_eq_self (V.indicator f) t]
  apply lintegral_congr
  intro x
  have he : t+x ∈ V ↔ x ∈ D := by change -t+(t+x) ∈ D ↔ _; simp
  by_cases hx : x ∈ D
  · rw [Set.indicator_of_mem hx,Set.indicator_of_mem (he.mpr hx)]
  · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem (mt he.mp hx)]

theorem ExactCell.torus_average (hD : ExactCell Γ D) (hm : MeasurableSet D) (hd : μ D = 1)
    (hU : ExactCell Λ U) (hn : MeasurableSet U) (hu : ν U = 1)
    (r : E →+ F) (hr : Measurable r) (hs : Function.Surjective r) (hΓ : ∀ a ∈ Γ, r a ∈ Λ)
    {f : F → ℝ≥0∞} (hf : Measurable f) (hp : ∀ a : Λ, ∀ x, f (a.val + x) = f x) :
    (∫⁻ x in D, f (r x) ∂μ) = ∫⁻ y in U, f y ∂ν := by
  have hμ : IsFiniteMeasure (μ.restrict D) := ⟨by simp [hd]⟩
  have hν : IsFiniteMeasure (ν.restrict U) := ⟨by simp [hu]⟩
  have h (y : F) : (∫⁻ x in D, f (y + r x) ∂μ) = ∫⁻ x in D, f (r x) ∂μ := by
    obtain ⟨t,rfl⟩ := hs y
    simpa only [map_add] using hD.translate_integral (μ:=μ) hm (f:=fun x => f (r x))
      (fun a x => by rw [map_add]; exact hp ⟨_,hΓ _ a.property⟩ _) t
  have h' (x : E) : (∫⁻ y in U, f (y + r x) ∂ν) = ∫⁻ y in U, f y ∂ν := by
    simpa only [add_comm (r x)] using hU.translate_integral (μ:=ν) hn hp (r x)
  have he := lintegral_lintegral_swap (μ:=ν.restrict U) (ν:=μ.restrict D)
    (f:=fun y x => f (y + r x)) (hf.comp (measurable_fst.add (hr.comp measurable_snd))).aemeasurable
  simp_rw [h,h'] at he
  simpa [hd,hu] using he

theorem ExactCell.torus_periodization (hD : ExactCell Γ D) (hm : MeasurableSet D) (hd : μ D = 1)
    (hU : ExactCell Λ U) (hn : MeasurableSet U) (hu : ν U = 1)
    (r : E →+ F) (hr : Measurable r) (hs : Function.Surjective r) (hΓ : ∀ a ∈ Γ, r a ∈ Λ)
    {f : F → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in D, ∑' a : Λ, f (a.val + r x) ∂μ) = ∫⁻ y, f y ∂ν := by
  let g (y : F) := ∑' a : Λ, f (a.val+y)
  have hg : Measurable g := Measurable.tsum (fun a => hf.comp (measurable_const_add a.val))
  have hp (a : Λ) (y : F) : g (a.val + y) = g y := by
    exact (show g (a.val + y) = ∑' b : Λ, f ((Equiv.addRight a b).val + y) by
      simp only [g,Equiv.coe_addRight,AddSubgroup.coe_add,add_assoc]).trans
        ((Equiv.addRight a).tsum_eq (fun b => f (b.val + y)))
  refine (hD.torus_average hm hd hU hn hu r hr hs hΓ hg hp).trans ?_
  unfold g
  rw [lintegral_tsum (μ:=ν.restrict U) (f:=fun (a : Λ) y => f (a.val+y))
    (fun a => (hf.comp (measurable_const_add a.val)).aemeasurable)]
  exact ((exactCell_fundamental hU hn ν).lintegral_eq_tsum'' f).symm

end
end Matrices
