module

public import Proofs.FailureTrace
public import Proofs.FailureMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Failure
open Filter Topology MeasureTheory
open scoped NNReal
theorem explicit_failure :
    ∃ (μ : Measure ℝ≥0) (F : Matrix (Fin 4) (Fin 8) ℂ),
      IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x = 1 ∨ x = 1000000000000) ∧
      μ.real {1} = 997001999999000001/997999999999002000 ∧
      μ.real {1000000000000} = 998000000001999/997999999999002000 ∧
      (∀ i, (Fᴴ*F) i i = 1) ∧
      let b : ℝ≥0 := 1001/998
      let h : ℝ := (1/2)/(1/2+b)
      (∫ x, centred h b x ∂μ) = 0 ∧ powerError μ (1/2) F < 1-h*b := by
  refine ⟨law,F,law_prob,?_,?_,?_,unit_columns,law_center,?_⟩
  · rw [ae_iff, law_spec _ (by measurability)]
    norm_num [Set.indicator,level]
  · rw [Measure.real,law_spec _ (measurableSet_singleton _)]
    norm_num [Set.indicator,level,prob]
  · rw [Measure.real,law_spec _ (measurableSet_singleton _)]
    norm_num [Set.indicator,level,prob]
  · have hh : (∫ x, rt (powerW F x) ∂Measure.pi (fun _ : Col => law)) < 3992/3000 := by
      rw [pi_mean _ (power_trace_integrable F)]
      simp_rw [←show ∀ b : Bits Col, powers b = fun i => level (b i) from fun b => rfl,
        trace_eq]
      exact expected_bound
    norm_num [powerError]
    linarith

end Failure

end ManovaMoments
