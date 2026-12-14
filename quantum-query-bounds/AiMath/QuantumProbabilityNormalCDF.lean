module

public import AiMath.QuantumProbabilityCharacteristic
public import AiMath.QuantumTailBinomial
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace AiMath.Quantum
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical

noncomputable def standardNormalCDF (t : ℝ) : ℝ := (gaussianReal 0 1).real (Iic t)
noncomputable def standardizedCount (n : ℕ) (w : Fin n → Bool) : ℝ :=
  normalizedWordSum (fun b => -fairSign b) n w

noncomputable def standardizedCountLaw (n : ℕ) : ProbabilityMeasure ℝ :=
  normalizedWordLaw (fun b => -fairSign b) n

theorem standardizedCount_eq (n : ℕ) (w : Fin n → Bool) :
    standardizedCount n w = (2*(OdlyzkoPoonen.trueBitCount w:ℝ)-(n:ℝ))/Real.sqrt (n:ℝ) := by
  unfold standardizedCount normalizedWordSum
  rw [Finset.sum_neg_distrib]
  change (Real.sqrt (n:ℝ))⁻¹*(-fairSignSum w)=_
  rw [fairSignSum_eq_trueBitCount]
  simp only [div_eq_mul_inv]
  ring

theorem standardizedCountLaw_tendsto :
    Tendsto standardizedCountLaw atTop (𝓝 standardNormalLaw) := by
  apply normalizedWordLaw_tendsto
  · rw [integral_neg, fairBitMeasure_mean]
    simp
  · simpa only [neg_sq] using fairBitMeasure_second_moment

theorem standardizedCountLaw_real_Iic (n : ℕ) (t : ℝ) :
    (standardizedCountLaw n : Measure ℝ).real (Iic t) =
      OdlyzkoPoonen.uniformProbability (fun w : Fin n → Bool => standardizedCount n w≤t) := by
  change ((fairWordMeasure n).map (standardizedCount n)).real (Iic t)=_
  rw [measureReal_def, Measure.map_apply (measurable_of_countable _) measurableSet_Iic]
  exact fairWordMeasure_real_event n _

/-- The actual standardized fair count converges at every fixed CDF cutoff. -/
theorem standardizedCount_cdf_tendsto (t : ℝ) :
    Tendsto (fun n : ℕ => OdlyzkoPoonen.uniformProbability
      (fun w : Fin n → Bool => standardizedCount n w≤t)) atTop (𝓝 (standardNormalCDF t)) := by
  letI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  have hf : (standardNormalLaw : Measure ℝ) (frontier (Iic t))=0 := by
    change gaussianReal 0 1 (frontier (Iic t))=0
    rw [frontier_Iic]
    simp
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    standardizedCountLaw_tendsto hf
  have hr := (ENNReal.tendsto_toReal (measure_ne_top (standardNormalLaw : Measure ℝ) (Iic t))).comp h
  have he (n : ℕ) : ((standardizedCountLaw n : Measure ℝ) (Iic t)).toReal =
      OdlyzkoPoonen.uniformProbability (fun w : Fin n → Bool => standardizedCount n w≤t) :=
    standardizedCountLaw_real_Iic n t
  change Tendsto (fun n : ℕ => ((standardizedCountLaw n : Measure ℝ) (Iic t)).toReal)
    atTop (𝓝 (standardNormalCDF t)) at hr
  have hfun : (fun n : ℕ => ((standardizedCountLaw n : Measure ℝ) (Iic t)).toReal) =
      (fun n : ℕ => OdlyzkoPoonen.uniformProbability
        (fun w : Fin n → Bool => standardizedCount n w≤t)) := funext he
  rw [hfun] at hr
  exact hr

/-- Continuity of the limiting CDF follows from the atomless finite Gaussian
measure, rather than a separate assumed normal-CDF regularity assertion. -/
theorem standardNormalCDF_continuous : Continuous standardNormalCDF := by
  letI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  apply continuous_iff_continuousAt.mpr
  intro x
  have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Iic (x+1)) (gaussianReal 0 1) := by
    exact (integrable_const (1:ℝ)).integrableOn
  have hc := hi.continuousOn_Iic_primitive_Iic x (by simp)
  have hca := hc.continuousAt (Iic_mem_nhds (by linarith : x<x+1))
  have heq : (fun b : ℝ => ∫ _y in Iic b, (1:ℝ) ∂gaussianReal 0 1)=standardNormalCDF := by
    funext b
    simp [standardNormalCDF, Measure.real]
  rw [heq] at hca
  exact hca

#print axioms standardizedCount_cdf_tendsto
#print axioms standardNormalCDF_continuous
end AiMath.Quantum
