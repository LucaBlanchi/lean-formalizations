module

public import Matrices.FlagAverage
public import Matrices.MixedUncurry

@[expose] public section


namespace Matrices
open MeasureTheory
open scoped ENNReal

theorem pi_count_eq_count {ι : Type*} [Fintype ι] (Z : ι → Type*) [∀ i, MeasurableSpace (Z i)]
    [∀ i, Countable (Z i)] [∀ i, MeasurableSingletonClass (Z i)] :
    (Measure.pi (fun i => (Measure.count : Measure (Z i)))) = Measure.count := by
  apply Measure.ext_of_singleton
  intro z
  simp only [Measure.pi_singleton, Measure.count_singleton, Finset.prod_const_one]

variable {r : ℕ} (m : Fin r → ℕ)

abbrev UpperEntries (K : Type*) (a : UpperPair r) :=
  Matrix (Fin (m a.val.1)) (Fin (m a.val.2)) K

noncomputable def flagCubeMeasure (a : UpperPair r) : Measure (UpperEntries m ℝ a) :=
  (matrixVolume _ _).restrict (matrixCube _ _)

instance flagCubeMeasure_probability (a : UpperPair r) : IsProbabilityMeasure (flagCubeMeasure m a) := by
  constructor
  rw [flagCubeMeasure, Measure.restrict_apply_univ, matrixCube, matrixVolume_unit_cube]

/-- Separate all integral upper entries from the real shears in a single step. -/
theorem flag_sum_integral {f : FlagVariables m → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂Measure.pi (flagBlockMeasure m)) =
      ∫⁻ x, ∑' z : ∀ a, UpperEntries m ℤ a, f (fun a => (x a, z a)) ∂Measure.pi (flagCubeMeasure m) := by
  let _ : ∀ a, Countable (UpperEntries m ℤ a) := fun a =>
    inferInstanceAs (Countable (Fin (m a.val.1) → Fin (m a.val.2) → ℤ))
  let _ : ∀ a, MeasurableSingletonClass (UpperEntries m ℤ a) := fun a =>
    inferInstanceAs (MeasurableSingletonClass (Fin (m a.val.1) → Fin (m a.val.2) → ℤ))
  have he := lintegral_mixed_iterated (flagCubeMeasure m)
    (fun a => (Measure.count : Measure (UpperEntries m ℤ a))) hf
  rw [pi_count_eq_count (UpperEntries m ℤ)] at he
  simp only [lintegral_count] at he
  exact he

end Matrices
