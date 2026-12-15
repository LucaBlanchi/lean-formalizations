module

public import Matrices.FiniteInvariantProbability

@[expose] public section

namespace Matrices
open Set MeasureTheory
open scoped ENNReal
noncomputable section

variable {A B : Type*} [AddGroup A] [AddGroup B] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableAdd A] [MeasurableAdd B] [Fintype B]
    [MeasurableSingletonClass B] (μ : Measure A) [μ.IsAddLeftInvariant]
    [IsProbabilityMeasure μ] (f : A →+ B)

 theorem finite_pushforward_finset (hf : Measurable f) (hs : Function.Surjective f) (S : Finset B) :
    μ (f ⁻¹' (S : Set B)) = (S.card : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  let ν := Measure.map f μ
  have hν : ν.IsAddLeftInvariant := isAddLeftInvariant_map f.toAddHom hf hs
  have hp : ν univ = 1 := by
    change (Measure.map f μ) univ = 1
    rw [Measure.map_apply hf MeasurableSet.univ,preimage_univ,measure_univ]
  have he := finite_invariant_finset ν hp S
  change (Measure.map f μ) (S : Set B) = _ at he
  rwa [Measure.map_apply hf (Set.toFinite _).measurableSet] at he

end
end Matrices
