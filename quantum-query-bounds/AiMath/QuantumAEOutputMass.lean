module

public import AiMath.QuantumAEProgram
public import AiMath.QuantumAEVendor.Papers.arxiv_2608_00741.AmplitudeEstimation

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Papers.arxiv_2608_00741
attribute [local instance] Classical.propDecidable

/-- The probability used by the upstream QAE theorem is the exact finite Born
event mass, including for arbitrary real-valued estimator events. -/
theorem ae_output_outerMeasure_eq_mass {S W : Type*} [Fintype S] [Fintype W]
    (C : QuantumOracleCircuit S W)
    (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S)
    (E : Set (S×OracleMode×W)) :
    ((C.outputDist U).toOuterMeasure E).toReal=
      ∑z,if z∈E then Complex.normSq ((C.run U).ofLp z) else 0 := by
  classical
  rw [PMF.toOuterMeasure_apply,tsum_fintype]
  rw [ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro z hz
    by_cases h : z∈E
    · simp [h,Set.indicator_of_mem h,C.outputDist_apply,Complex.normSq_eq_norm_sq]
    · simp [h,Set.indicator_of_notMem h]
  · intro z hz
    by_cases h : z∈E
    · simp [h,Set.indicator_of_mem h,C.outputDist_apply]
    · simp [h,Set.indicator_of_notMem h]

#print axioms ae_output_outerMeasure_eq_mass
end AiMath.Quantum
