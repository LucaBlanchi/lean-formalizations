module

public import AiMath.QuantumProbabilitySigns
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

@[expose] public section

namespace AiMath.Quantum
open MeasureTheory
open scoped BigOperators Classical

/-- Canonical probability measures associated with the existing finite
uniform word law. These definitions add no probabilistic assumptions. -/
noncomputable def fairBitMeasure : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure
noncomputable def fairWordMeasure (n : ℕ) : Measure (Fin n → Bool) :=
  (PMF.uniformOfFintype (Fin n → Bool)).toMeasure

instance fairBitMeasure_isProbabilityMeasure : IsProbabilityMeasure fairBitMeasure := by
  unfold fairBitMeasure
  infer_instance
instance fairWordMeasure_isProbabilityMeasure (n : ℕ) : IsProbabilityMeasure (fairWordMeasure n) := by
  unfold fairWordMeasure
  infer_instance

theorem fairWordMeasure_eq_pi (n : ℕ) :
    fairWordMeasure n = Measure.pi (fun _ : Fin n => fairBitMeasure) := by
  apply Measure.ext_of_singleton
  intro w
  rw [fairWordMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    Measure.pi_singleton]
  simp only [fairBitMeasure]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]
  simp [ENNReal.inv_pow]

/-- The measure presentation agrees with the original finite real-valued
probability for every event. -/
theorem fairWordMeasure_real_event (n : ℕ) (E : (Fin n → Bool) → Prop) :
    (fairWordMeasure n).real {w | E w} = OdlyzkoPoonen.uniformProbability E := by
  have hE : MeasurableSet {w : Fin n → Bool | E w} := (Set.to_countable _).measurableSet
  rw [fairWordMeasure, measureReal_def, PMF.toMeasure_uniformOfFintype_apply _ hE]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]
  unfold OdlyzkoPoonen.uniformProbability
  rw [Fintype.card_subtype]
  simp only [Set.mem_setOf_eq]

theorem fairBitMeasure_mean : ∫ b, fairSign b ∂fairBitMeasure = 0 := by
  rw [fairBitMeasure, PMF.integral_eq_sum]
  norm_num [PMF.uniformOfFintype_apply, fairSign]

theorem fairBitMeasure_second_moment : ∫ b, fairSign b^2 ∂fairBitMeasure = 1 := by
  rw [fairBitMeasure, PMF.integral_eq_sum]
  norm_num [PMF.uniformOfFintype_apply, fairSign]

#print axioms fairWordMeasure_real_event
end AiMath.Quantum
