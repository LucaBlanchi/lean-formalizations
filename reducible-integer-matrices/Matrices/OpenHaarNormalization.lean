module

public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

namespace Matrices
open Set MeasureTheory
open scoped ENNReal
noncomputable section

 theorem openHaar_normalization {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [MeasurableSpace G] [MeasurableSpace H] [BorelSpace G] [BorelSpace H]
    [LocallyCompactSpace G] [SecondCountableTopology G] [SecondCountableTopology H]
    (μ : Measure H) [μ.IsHaarMeasure] (ν : Measure G) [ν.IsHaarMeasure]
    (j : G →* H) (hj : Topology.IsOpenEmbedding j) (C : Set G)
    (hC : ν C = 1) (hμ : μ (j '' C) = 1) : μ.comap j = ν := by
  have hh : (μ.comap j).IsHaarMeasure := Measure.IsHaarMeasure.comap (mH:=inferInstance) μ hj
  have he := Measure.isMulLeftInvariant_eq_smul (μ.comap j) ν
  have hc : Measure.haarScalarFactor (μ.comap j) ν = 1 := by
    have hv := congrArg (fun m : Measure G => m C) he
    rw [hj.measurableEmbedding.comap_apply,hμ,Measure.smul_apply,hC] at hv
    have hv' : ((Measure.haarScalarFactor (μ.comap j) ν : NNReal) : ℝ≥0∞) = 1 := by
      simpa using hv.symm
    exact_mod_cast hv'
  rw [hc,one_smul] at he
  exact he

end
end Matrices
