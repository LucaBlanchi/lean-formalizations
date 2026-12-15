module

public import Matrices.AdelicAdditiveMeasure
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory
open scoped Classical ENNReal NNReal
noncomputable section

variable (K : Type*) [Field K] [NumberField K]

/-- Ordinary Lebesgue measure, scaled by two for each complex coordinate. -/
def additiveArchHaar : Measure (InfiniteAdeleRing K) :=
  ((2:ℝ≥0∞) ^ InfinitePlace.nrComplexPlaces K) •
    Measure.map (additiveInfinityHomeomorph K).symm volume

instance additiveArchHaar_haar : (additiveArchHaar K).IsAddHaarMeasure := by
  let e := (InfiniteAdeleRing.ringEquiv_mixedSpace K).toAddEquiv.symm
  have hh : (Measure.map (additiveInfinityHomeomorph K).symm volume).IsAddHaarMeasure :=
    AddEquiv.isAddHaarMeasure_map volume e (additiveInfinityHomeomorph K).symm.continuous
      (additiveInfinityHomeomorph K).continuous
  exact Measure.IsAddHaarMeasure.smul _ (by positivity) (by finiteness)

theorem additiveArchHaar_apply (s : Set (mixedEmbedding.mixedSpace K)) (hs : MeasurableSet s) :
    additiveArchHaar K (additiveInfinityHomeomorph K ⁻¹' s) =
      2 ^ InfinitePlace.nrComplexPlaces K * volume s := by
  rw [additiveArchHaar,Measure.smul_apply,Measure.map_apply
    (additiveInfinityHomeomorph K).symm.continuous.measurable
    ((additiveInfinityHomeomorph K).continuous.measurable hs)]
  simp [Set.preimage_preimage]

def adelicSqrtDiscr : ℝ≥0∞ := (NNReal.sqrt ‖NumberField.discr K‖₊ : ℝ≥0)

theorem adelicSqrtDiscr_ne_zero : adelicSqrtDiscr K ≠ 0 := by
  simp [adelicSqrtDiscr,discr_ne_zero]

theorem adelicSqrtDiscr_ne_top : adelicSqrtDiscr K ≠ ∞ := ENNReal.coe_ne_top

theorem additiveArchHaar_cell : additiveArchHaar K (additiveInfinityCell K) = adelicSqrtDiscr K := by
  rw [additiveInfinityCell,additiveArchHaar_apply K _
    (ZSpan.fundamentalDomain_measurableSet (mixedEmbedding.latticeBasis K)),
    mixedEmbedding.volume_fundamentalDomain_latticeBasis,
    ← mul_assoc,← mul_pow,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_pow,one_mul]
  rfl

end
end Matrices
