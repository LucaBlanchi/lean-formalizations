module

public import Matrices.TwistedRightUnfold
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
namespace Matrices
open MeasureTheory
open scoped Classical ENNReal
noncomputable section
variable {Γ Δ H U : Type*} [Group Γ] [Group Δ] [Group H] [Group U]
    [Countable Γ] [Countable Δ]
    [MeasurableSpace H] [MeasurableMul H] [MeasurableInv H]
    [MeasurableSpace U] [MeasurableMul U] [MeasurableInv U]
    (j : Γ →* H) (hj : Function.Injective j) (k : Δ →* U) (hk : Function.Injective k)
    (μ : Measure H) (ν : Measure U) [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    [ν.IsMulLeftInvariant] [ν.IsInvInvariant] [SFinite ν]
    (D : Set H) (E : Set U) (hm : MeasurableSet D) (hn : MeasurableSet E)
    (hD : ∀ x : H,∃! a : j.range,a.val*x ∈ D)
    (hE : ∀ x : U,∃! a : k.range,a.val*x ∈ E)
include hj hk hm hn hD hE in
theorem coupled_right_unfold (A : Γ → U →* U) (β : Γ → Δ ≃* Δ)
    (hA : ∀ d,MeasurePreserving (A d) ν ν) (hc : ∀ d z,A d (k z)=k (β d z))
    {F : H → U → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    ∫⁻ h,∫⁻ u,F h u ∂ν ∂μ =
      ∫⁻ h in Inv.inv ⁻¹' D,∫⁻ u in Inv.inv ⁻¹' E,
        ∑' d : Γ,∑' v : Δ,F (h*j d) (A d u*k v) ∂ν ∂μ := by
  have hf (h : H) : Measurable (F h) := hF.comp (measurable_const.prodMk measurable_id)
  have he (h : H) :
      (∫⁻ u in Inv.inv ⁻¹' E,∑' d : Γ,∑' v : Δ,F (h*j d) (A d u*k v) ∂ν) =
        ∑' d : Γ,∫⁻ u,F (h*j d) u ∂ν := by
    rw [lintegral_tsum]
    · apply tsum_congr
      intro d
      exact twisted_right_unfold k hk ν E hn hE (A d) (β d) (hA d) (hc d) (hf (h*j d))
    · intro d
      exact (Measurable.tsum (fun v => (hf (h*j d)).comp
        ((hA d).measurable.mul_const (k v)))).aemeasurable
  symm
  calc
    _ = ∫⁻ h in Inv.inv ⁻¹' D,∑' d : Γ,∫⁻ u,F (h*j d) u ∂ν ∂μ :=
      lintegral_congr he
    _ = _ := rational_right_unfold j hj μ D hm hD hF.lintegral_prod_right
end
end Matrices
