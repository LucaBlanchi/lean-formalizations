module

public import Matrices.AdelicAdditiveBasisIntegral
public import Matrices.AdelicAdditiveArchAction

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace Set Filter Module MeasureTheory
open scoped Classical Topology ENNReal
noncomputable section

variable (K : Type*) [Field K] [NumberField K]

theorem finiteBasisEquiv_preserving :
    MeasurePreserving (finiteBasisEquiv K) (additiveFiniteVector ℚ (finrank ℚ K))
      (additiveFiniteHaar (𝓞 K) K) := by
  let μ := additiveFiniteVector ℚ (finrank ℚ K)
  let ν := additiveFiniteHaar (𝓞 K) K
  let e := finiteBasisEquiv K
  have he : Continuous e := finiteBasisEquiv_continuous K
  have hi : Continuous e.symm := finiteBasisEquiv_symm_continuous K
  have hμ : μ.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have hh : (μ.map e).IsAddHaarMeasure := AddEquiv.isAddHaarMeasure_map μ e he hi
  let S := (integralFiniteMap K).range
  have hm : MeasurableSet (S : Set (FiniteAdd K)) :=
    (integralFiniteMap_openEmbedding K).isOpen_range.measurableSet
  have hs : ν S = 1 := additiveFiniteHaar_integral (𝓞 K) K
  have hx : μ.map e S = 1 := by
    rw [Measure.map_apply he.measurable hm]
    have ha : e ⁻¹' (S : Set (FiniteAdd K)) = additiveFiniteUnit ℚ (finrank ℚ K) :=
      Set.ext (finiteBasisEquiv_integral K)
    rw [ha]
    exact additiveFiniteUnit_mass ℚ _
  have hLC := finite_adeles_locallyCompact K
  have h := Measure.isAddLeftInvariant_eq_smul (μ.map e) ν
  refine ⟨he.measurable,?_⟩
  let c := Measure.addHaarScalarFactor (μ.map e) ν
  have heq : μ.map e = c • ν := h
  have hc : (c : ℝ≥0∞) = 1 := by
    rw [heq,Measure.smul_apply,hs] at hx
    simpa using hx
  have h1 : c = 1 := ENNReal.coe_injective (by simpa using hc)
  rwa [h1,one_smul] at heq

end
end Matrices
