module

public import Matrices.LocalWeightedCompact

@[expose] public section

namespace Matrices
open Set MeasureTheory Topology
open scoped Classical ENNReal
noncomputable section

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F]
    [T2Space F] [SecondCountableTopology F] [LocallyCompactSpace F]
    [MeasurableSpace F] [BorelSpace F] (ν : Measure F) [ν.IsAddHaarMeasure]
    (O : Subring F) [IsLocalRing O] [Fintype (IsLocalRing.ResidueField O)]
    [MeasurableSpace (IsLocalRing.ResidueField O)]
    [MeasurableSingletonClass (IsLocalRing.ResidueField O)]
    [MeasurableAdd (IsLocalRing.ResidueField O)]
    (hO : ν (O : Set F) = 1) (ho : IsOpen (O : Set F))

local instance normalizedScalarUnits_borel : BorelSpace Fˣ :=
  units_borel_of_inducing _ Units.isEmbedding_val₀.isInducing

def localResidueCorrection (q : ℕ) : ℝ≥0∞ := (q:ℝ≥0∞)*((q-1:ℕ):ℝ≥0∞)⁻¹

def localMultiplicativeHaar : Measure Fˣ :=
  localResidueCorrection (Fintype.card (IsLocalRing.ResidueField O)) • localUnitWeighted ν O hO

include ho in
omit [MeasurableSpace (IsLocalRing.ResidueField O)]
    [MeasurableSingletonClass (IsLocalRing.ResidueField O)]
    [MeasurableAdd (IsLocalRing.ResidueField O)] in
 theorem localMultiplicativeHaar_isHaar : (localMultiplicativeHaar ν O hO).IsHaarMeasure := by
  have hw := localUnitWeighted_isHaar ν O hO ho
  have hq : 2 ≤ Fintype.card (IsLocalRing.ResidueField O) := Fintype.one_lt_card
  have hn : ((Fintype.card (IsLocalRing.ResidueField O)-1:ℕ):ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (show Fintype.card (IsLocalRing.ResidueField O)-1 ≠ 0 by omega)
  apply Measure.IsHaarMeasure.smul
  · unfold localResidueCorrection
    apply mul_ne_zero
    · exact_mod_cast Fintype.card_ne_zero
    · exact ENNReal.inv_ne_zero.mpr (by finiteness)
  · exact ENNReal.mul_ne_top (by finiteness) (ENNReal.inv_ne_top.mpr hn)

include ho in
 theorem localMultiplicativeHaar_compact (hm : Measurable (IsLocalRing.residue O)) :
    localMultiplicativeHaar ν O hO (O.toSubmonoid.units : Set Fˣ) = 1 := by
  rw [localMultiplicativeHaar,Measure.smul_apply,smul_eq_mul,
    localUnitWeighted_compact ν O hO ho,compactSubring_unit_mass ν O ho hO hm]
  let q := Fintype.card (IsLocalRing.ResidueField O)
  have hq : 2 ≤ q := Fintype.one_lt_card
  have h0 : (q:ℝ≥0∞) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have h1 : (q-1:ℕ) ≠ 0 := by omega
  have h10 : ((q-1:ℕ):ℝ≥0∞) ≠ 0 := by exact_mod_cast h1
  change (q:ℝ≥0∞)*((q-1:ℕ):ℝ≥0∞)⁻¹*
    (((q-1:ℕ):ℝ≥0∞)*(q:ℝ≥0∞)⁻¹) = 1
  calc
    _ = ((q:ℝ≥0∞)*(q:ℝ≥0∞)⁻¹) *
      (((q-1:ℕ):ℝ≥0∞)⁻¹*((q-1:ℕ):ℝ≥0∞)) := by ac_rfl
    _ = 1 := by rw [ENNReal.mul_inv_cancel h0 (by finiteness),
      ENNReal.inv_mul_cancel h10 (by finiteness),one_mul]

end
end Matrices
