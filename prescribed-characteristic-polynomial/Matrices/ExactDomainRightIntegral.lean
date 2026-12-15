module

public import Matrices.ExactGroupDomain
public import Mathlib.MeasureTheory.Group.LIntegral

@[expose] public section

namespace Matrices
open MeasureTheory
open scoped ENNReal
noncomputable section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (Λ : Subgroup G) [Countable Λ]
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    {D : Set G}

theorem exactDomain_right_integral (hD : ∀ x : G, ∃! a : Λ, a.val*x ∈ D)
    (hm : MeasurableSet D) {f : G → ℝ≥0∞}
    (hf : ∀ a : Λ, ∀ x, f (a.val*x)=f x) (t : G) :
    ∫⁻ x in D, f (x*t) ∂μ = ∫⁻ x in D, f x ∂μ := by
  let V := (fun x : G => x*t⁻¹) ⁻¹' D
  have hV : ∀ x : G, ∃! a : Λ, a.val*x ∈ V := by
    intro x
    obtain ⟨a,ha,hu⟩ := hD (x*t⁻¹)
    exact ⟨a,by simpa only [V,Set.mem_preimage,mul_assoc] using ha,
      fun b hb => hu b (by simpa only [V,Set.mem_preimage,mul_assoc] using hb)⟩
  have hv : MeasurableSet V := (continuous_mul_const t⁻¹).measurable hm
  have hdf : IsFundamentalDomain Λ D μ := IsFundamentalDomain.mk' hm.nullMeasurableSet hD
  have hvf : IsFundamentalDomain Λ V μ := IsFundamentalDomain.mk' hv.nullMeasurableSet hV
  rw [←hvf.setLIntegral_eq hdf f hf,←lintegral_indicator hm,←lintegral_indicator hv,
    ←lintegral_mul_right_eq_self (V.indicator f) t]
  apply lintegral_congr
  intro x
  have he : x*t ∈ V ↔ x ∈ D := by
    change (x*t)*t⁻¹ ∈ D ↔ x ∈ D
    rw [mul_inv_cancel_right]
  by_cases hx : x ∈ D
  · rw [Set.indicator_of_mem hx,Set.indicator_of_mem (he.mpr hx)]
  · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem (mt he.mp hx)]

end
end Matrices
