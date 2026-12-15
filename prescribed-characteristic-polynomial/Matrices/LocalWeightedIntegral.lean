module

public import Matrices.LocalNormalizedHaar

@[expose] public section

namespace Matrices
open Set MeasureTheory Topology
open scoped ENNReal
noncomputable section

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F]
    [T2Space F] [SecondCountableTopology F] [LocallyCompactSpace F]
    [MeasurableSpace F] [BorelSpace F] (ν : Measure F) [ν.IsAddHaarMeasure]
    (O : Subring F) (hO : ν (O : Set F) = 1) (ho : IsOpen (O : Set F))

local instance weightedIntegralUnits_borel : BorelSpace Fˣ :=
  units_borel_of_inducing _ Units.isEmbedding_val₀.isInducing

include ho in
omit [T2Space F] in
 theorem localUnitWeighted_cancel {φ : Fˣ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ u, ENNReal.ofReal (localScalarModule ν (O : Set F) hO u) * φ u ∂localUnitWeighted ν O hO =
      ∫⁻ u, φ u ∂localUnitAdditive ν := by
  have hm := (localScalarModule_continuous ν O hO ho).measurable
  have hw : Measurable (fun u : Fˣ => ENNReal.ofReal (localUnitWeight ν O hO u)) := hm.inv.ennreal_ofReal
  rw [localUnitWeighted]
  calc
    ∫⁻ u, ENNReal.ofReal (localScalarModule ν (O : Set F) hO u) * φ u
        ∂(localUnitAdditive ν).withDensity (fun u => ENNReal.ofReal (localUnitWeight ν O hO u)) =
        ∫⁻ u, ENNReal.ofReal (localUnitWeight ν O hO u) *
              (ENNReal.ofReal (localScalarModule ν (O : Set F) hO u) * φ u) ∂localUnitAdditive ν :=
      lintegral_withDensity_eq_lintegral_mul _ hw (hm.ennreal_ofReal.mul hφ)
    _ = _ := by
      apply lintegral_congr
      intro u
      have hp := localScalarModule_pos ν (O : Set F) hO u
      change ENNReal.ofReal ((localScalarModule ν (O : Set F) hO u)⁻¹) *
    (ENNReal.ofReal (localScalarModule ν (O : Set F) hO u) * φ u) = φ u
      rw [←mul_assoc,←ENNReal.ofReal_mul (inv_pos.mpr hp).le,inv_mul_cancel₀ hp.ne',ENNReal.ofReal_one,one_mul]

omit [SecondCountableTopology F] [LocallyCompactSpace F] [ν.IsAddHaarMeasure] in
 theorem unit_comap_integral_le (φ : F → ℝ≥0∞) (_hφ : Measurable φ) :
    ∫⁻ u : Fˣ, φ u.val ∂localUnitAdditive ν ≤ ∫⁻ x, φ x ∂ν := by
  have hj : MeasurableEmbedding (Units.val : Fˣ → F) := IsOpenUnits.isOpenEmbedding_unitsVal.measurableEmbedding
  rw [←hj.lintegral_map,localUnitAdditive,hj.map_comap]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

include ho in
 theorem localUnitWeighted_integral_le (φ : F → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ u : Fˣ, ENNReal.ofReal (localScalarModule ν (O : Set F) hO u) * φ u.val ∂localUnitWeighted ν O hO ≤
      ∫⁻ x, φ x ∂ν := by
  have hm : Measurable (fun u : Fˣ => φ u.val) := hφ.comp Units.continuous_val.measurable
  exact (localUnitWeighted_cancel ν O hO ho hm).le.trans (unit_comap_integral_le ν φ hφ)

end
end Matrices
