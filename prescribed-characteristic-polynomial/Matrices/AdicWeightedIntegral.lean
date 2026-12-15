module

public import Matrices.AdicMultiplicativeHaar
public import Matrices.LocalWeightedIntegral
public import Matrices.PrimitiveFiniteProbability

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
variable (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

def adicIntegralWeight (u : AdicUnit K v) : ℝ≥0∞ :=
  (v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator (fun _ => (1:ℝ≥0∞)) u.val *
    ENNReal.ofReal (localAdicModule K v u)

 theorem adicIntegralWeight_measurable : Measurable (adicIntegralWeight K v) := by
  have hs : MeasurableSet (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    (Valued.isOpen_valuationSubring (v.adicCompletion K)).measurableSet
  exact ((measurable_const.indicator hs).comp Units.continuous_val.measurable).mul
    (localAdicModule_continuous K v).measurable.ennreal_ofReal

 theorem adicIntegralWeight_integral :
    ∫⁻ u, adicIntegralWeight K v u ∂adicUnitHaar K v ≤
      localResidueCorrection v.asIdeal.absNorm := by
  let φ : v.adicCompletion K → ℝ≥0∞ :=
    (v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator (fun _ => 1)
  have hs : MeasurableSet (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    (Valued.isOpen_valuationSubring (v.adicCompletion K)).measurableSet
  have hφ : Measurable φ := measurable_const.indicator hs
  have hb := localUnitWeighted_integral_le (localAdditiveHaar K v)
    (Valued.v.integer : Subring (v.adicCompletion K)) (localAdditiveHaar_integer K v)
    (Valued.isOpen_valuationSubring (v.adicCompletion K)) φ hφ
  have hc : Fintype.card (ResidueAt K v) = v.asIdeal.absNorm := residueAt_card K v
  change (∫⁻ u, adicIntegralWeight K v u ∂
    (localResidueCorrection (Fintype.card (ResidueAt K v)) •
      localUnitWeighted (localAdditiveHaar K v) (Valued.v.integer) (localAdditiveHaar_integer K v))) ≤ _
  rw [hc,lintegral_smul_measure,smul_eq_mul]
  calc
    _ = localResidueCorrection v.asIdeal.absNorm *
        (∫⁻ u : AdicUnit K v, ENNReal.ofReal (localAdicModule K v u) * φ u.val
          ∂localUnitWeighted (localAdditiveHaar K v) (Valued.v.integer) (localAdditiveHaar_integer K v)) := by
      congr 1
      apply lintegral_congr
      intro u
      exact mul_comm _ _
    _ ≤ localResidueCorrection v.asIdeal.absNorm * (∫⁻ x, φ x ∂localAdditiveHaar K v) :=
      mul_le_mul le_rfl hb bot_le bot_le
    _ = _ := by
      rw [lintegral_indicator hs,lintegral_one,Measure.restrict_apply_univ,localAdditiveHaar_integer,mul_one]

end
end Matrices
