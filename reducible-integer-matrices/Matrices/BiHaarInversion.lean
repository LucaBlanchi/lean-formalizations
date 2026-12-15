module

public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section
namespace Matrices
open MeasureTheory
open scoped ENNReal
noncomputable section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
open MeasureTheory.Measure in
/-- The involution argument for inner regular Haar measure also works in a
noncommutative group once right invariance has been established. -/
theorem biHaar_inversion (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] :
    μ.IsInvInvariant := by
  constructor
  let c : ℝ≥0∞ := haarScalarFactor μ.inv μ
  have hc : μ.inv = c • μ := isMulLeftInvariant_eq_smul_of_innerRegular μ.inv μ
  have he : Measure.map Inv.inv (Measure.map Inv.inv μ) = c ^ 2 • μ := by
    rw [← inv_def μ,hc,Measure.map_smul _ measurable_inv.aemeasurable,← inv_def μ,hc,smul_smul,pow_two]
  rw [Measure.map_map measurable_inv measurable_inv,inv_involutive.comp_self,Measure.map_id] at he
  let A : TopologicalSpace.PositiveCompacts G := Classical.arbitrary _
  have hx : c^2 * μ A = 1^2 * μ A := by
    conv_rhs => rw [he]
    simp
  have hu := (ENNReal.mul_left_inj (measure_pos_of_nonempty_interior _ A.interior_nonempty).ne'
    A.isCompact.measure_ne_top).mp hx
  rw [hc,(ENNReal.pow_right_strictMono two_ne_zero).injective hu,one_smul]

end
end Matrices
