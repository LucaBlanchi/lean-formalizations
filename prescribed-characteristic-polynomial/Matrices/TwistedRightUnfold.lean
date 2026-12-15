module

public import Matrices.RationalRightUnfold

@[expose] public section
namespace Matrices
open MeasureTheory
open scoped Classical ENNReal
noncomputable section
variable {Γ G : Type*} [Group Γ] [Group G] [Countable Γ]
    [MeasurableSpace G] [MeasurableMul G] [MeasurableInv G]
    (j : Γ →* G) (hj : Function.Injective j) (μ : Measure G)
    [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    (D : Set G) (hm : MeasurableSet D) (hD : ∀ x : G,∃! a : j.range,a.val*x ∈ D)
include hj hm hD in
theorem twisted_right_unfold (A : G →* G) (β : Γ ≃* Γ)
    (hA : MeasurePreserving A μ μ) (hc : ∀ z,A (j z)=j (β z))
    {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g in Inv.inv ⁻¹' D,∑' z : Γ,f (A g*j z) ∂μ = ∫⁻ x,f x ∂μ := by
  have he (g : G) : (∑' z : Γ,f (A g*j z)) = ∑' z : Γ,(f ∘ A) (g*j z) := by
    rw [←β.toEquiv.tsum_eq (fun z : Γ => f (A g*j z))]
    apply tsum_congr
    intro z
    change f (A g*j (β z)) = f (A (g*j z))
    rw [map_mul,hc]
  simp_rw [he]
  rw [rational_right_unfold j hj μ D hm hD (hf.comp hA.measurable)]
  exact hA.lintegral_comp hf
end
end Matrices
