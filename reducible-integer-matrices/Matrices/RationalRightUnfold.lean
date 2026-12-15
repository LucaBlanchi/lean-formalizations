module

public import Matrices.ExactGroupDomain
public import Mathlib.MeasureTheory.Group.LIntegral

@[expose] public section
namespace Matrices
open Set MeasureTheory
open scoped Classical ENNReal
noncomputable section
variable {Γ G : Type*} [Group Γ] [Group G] (j : Γ →* G) (hj : Function.Injective j)
def inverseRangeEquiv : Γ ≃ j.range := Equiv.ofBijective
  (fun z => ⟨j z⁻¹,⟨z⁻¹,rfl⟩⟩) (by
    constructor
    · intro z w hz
      exact inv_injective (hj (congrArg Subtype.val hz))
    · rintro ⟨_,w,rfl⟩
      exact ⟨w⁻¹,Subtype.ext (by dsimp only;rw [inv_inv])⟩)
variable [Countable Γ] [MeasurableSpace G] [MeasurableMul G] [MeasurableInv G]
local instance rangeRight_countable : Countable j.range := by
  let q (z : Γ) : j.range := ⟨j z,⟨z,rfl⟩⟩
  have hs : Function.Surjective q := by
    rintro ⟨_,z,rfl⟩
    exact ⟨z,rfl⟩
  exact hs.countable

include hj in
theorem rational_right_unfold (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    (D : Set G) (hm : MeasurableSet D) (hD : ∀ x : G,∃! a : j.range,a.val*x ∈ D)
    {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g in Inv.inv ⁻¹' D,∑' z : Γ,f (g*j z) ∂μ = ∫⁻ x,f x ∂μ := by
  have hdf : IsFundamentalDomain j.range D μ := IsFundamentalDomain.mk' hm.nullMeasurableSet hD
  rw [←lintegral_indicator (hm.preimage measurable_inv),←lintegral_inv_eq_self,
    ←lintegral_inv_eq_self f,hdf.lintegral_eq_tsum'' (fun g => f g⁻¹),←lintegral_tsum]
  · rw [←lintegral_indicator hm]
    apply lintegral_congr
    intro g
    by_cases h : g∈D
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem (by simpa using h : g⁻¹ ∈ Inv.inv ⁻¹' D)]
      rw [←(inverseRangeEquiv j hj).tsum_eq]
      apply tsum_congr
      intro z
      change f (g⁻¹*j z) = f (j z⁻¹*g)⁻¹
      rw [map_inv,mul_inv_rev,inv_inv]
    · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (by simpa using h : g⁻¹ ∉ Inv.inv ⁻¹' D)]
  · intro γ
    exact (hf.comp (measurable_const_mul γ.val).inv).aemeasurable
end
end Matrices
