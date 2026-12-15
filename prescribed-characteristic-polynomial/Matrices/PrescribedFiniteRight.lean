module

public import Matrices.CentralizerUnimodular

@[expose] public section

namespace Matrices
open MeasureTheory MeasureTheory.Measure TopologicalSpace NumberField
open scoped ENNReal
noncomputable section

private theorem adelic_rect {K : Type} [Field K] [NumberField K] {n : ℕ}
    (S : Set (ArchAdelicGL K n)) (T : Set (FiniteAdelicGL K n))
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    canonicalAdelicHaar K n ((adelicGLProduct K n) ⁻¹' (S ×ˢ T)) =
      archAdelicHaar K n S * finiteAdelicHaar K n T := by
  rw [canonicalAdelicHaar,productAdelicHaar,
    Measure.map_apply (show Measurable (adelicGLProduct K n).symm from (adelicGLProduct K n).symm.continuous.measurable)
      ((hS.prod hT).preimage (show Measurable (adelicGLProduct K n) from (adelicGLProduct K n).continuous.measurable)),
    ← Set.preimage_comp]
  have h : (adelicGLProduct K n) ∘ (adelicGLProduct K n).symm = id :=
    funext ((adelicGLProduct K n).apply_symm_apply)
  rw [h,Set.preimage_id,Measure.prod_prod]

instance finiteAdelicHaar_right (K : Type) [Field K] [NumberField K] (n : ℕ) :
    (finiteAdelicHaar K n).IsMulRightInvariant := by
  constructor
  intro g
  let e := adelicGLProduct K n
  have hl : LocallyCompactSpace (ArchAdelicGL K n) := (archGLSplit K n).toHomeomorph.isOpenEmbedding.locallyCompactSpace
  obtain ⟨B,hc,hB⟩ := exists_compact_mem_nhds (1 : ArchAdelicGL K n)
  let L := interior B
  have hL : MeasurableSet L := isOpen_interior.measurableSet
  refine Measure.ext fun T hT => ?_
  rw [Measure.map_apply (measurable_mul_const g) hT]
  apply (ENNReal.mul_right_inj
    (isOpen_interior.measure_pos (archAdelicHaar K n) ⟨1,mem_interior_iff_mem_nhds.mpr hB⟩).ne'
    (lt_of_le_of_lt (measure_mono interior_subset) hc.measure_lt_top).ne).mp
  rw [← adelic_rect _ _ hL (hT.preimage (measurable_mul_const g)),← adelic_rect _ _ hL hT]
  have he : e ⁻¹' (L ×ˢ ((· * g) ⁻¹' T)) =
      (· * e.symm (1,g)) ⁻¹' (e ⁻¹' (L ×ˢ T)) := by
    ext x; simp [Set.mem_prod]
  change canonicalAdelicHaar K n (e ⁻¹' (L ×ˢ ((· * g) ⁻¹' T))) = _
  rw [he]
  exact measure_preimage_mul_right _ _ _

end
end Matrices
