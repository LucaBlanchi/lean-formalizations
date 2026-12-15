module

public import Mathlib.MeasureTheory.Group.LIntegral

@[expose] public section
namespace Matrices
open MeasureTheory
open scoped ENNReal
noncomputable section
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G]
    (μ : Measure G) [μ.IsInvInvariant]
theorem inverse_cell_integral (D : Set G) (f : G → ℝ≥0∞) :
    ∫⁻ u in Inv.inv ⁻¹' D,f u ∂μ = ∫⁻ u in D,f u⁻¹ ∂μ := by
  simpa only [inv_inv] using (Measure.measurePreserving_inv μ).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.inv G).measurableEmbedding (fun u => f u⁻¹) D
end
end Matrices
