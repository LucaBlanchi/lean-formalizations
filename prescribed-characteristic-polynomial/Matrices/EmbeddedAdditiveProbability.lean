module

public import Matrices.PrescribedHaar
public import Matrices.FinitePushforwardProbability

@[expose] public section

namespace Matrices
open Set MeasureTheory
noncomputable section

variable {H A : Type*} [AddGroup H] [AddGroup A] [MeasurableSpace H] [MeasurableSpace A]
    [MeasurableAdd H] [MeasurableAdd A] (μ : Measure A) [μ.IsAddLeftInvariant]
    (j : H →+ A) (hj : MeasurableEmbedding j)

include hj in
omit [MeasurableAdd H] in
 theorem embeddedAdditive_leftInvariant : (μ.comap j).IsAddLeftInvariant where
  map_add_left_eq_self a := by
    have hp := Prescribed.preserving_comap hj (measurePreserving_add_left μ (j a))
      (add_right_injective (j a)) (add_left_surjective a) (fun x => j.map_add a x)
    exact hp.map_eq

include hj in
omit [MeasurableAdd H] [MeasurableAdd A] [μ.IsAddLeftInvariant] in
 theorem embeddedAdditive_probability (hμ : μ (range j) = 1) : IsProbabilityMeasure (μ.comap j) := by
  constructor
  rw [hj.comap_apply,image_univ,hμ]

end
end Matrices
