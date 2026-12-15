module

public import Mathlib.MeasureTheory.Measure.Haar.Basic

@[expose] public section

namespace Matrices
open Set TopologicalSpace MeasureTheory
noncomputable section

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]

def compactGroupHaar : Measure G := Measure.haarMeasure
  { carrier := univ, isCompact' := isCompact_univ,
    interior_nonempty' := by rw [interior_univ];exact univ_nonempty }

instance compactGroupHaar_haar : (compactGroupHaar G).IsHaarMeasure := by
  unfold compactGroupHaar
  infer_instance

instance compactGroupHaar_probability : IsProbabilityMeasure (compactGroupHaar G) :=
  ⟨Measure.haarMeasure_self⟩

end
end Matrices
