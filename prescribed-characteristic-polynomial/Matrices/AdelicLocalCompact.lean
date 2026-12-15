module

public import Matrices.AdelicCompactIntegers
public import Matrices.AdelicTopology

@[expose] public section

namespace Matrices
open IsDedekindDomain NumberField Filter

/-- The finite adele ring has compact open local integer subrings. -/
theorem finite_adeles_locallyCompact (K : Type*) [Field K] [NumberField K] :
    LocallyCompactSpace (FiniteAdeleRing (𝓞 K) K) := by
  have hC (v : HeightOneSpectrum (𝓞 K)) : CompactSpace (v.adicCompletionIntegers K) :=
    adic_integer_compact (K := K) v
  have hL (v : HeightOneSpectrum (𝓞 K)) : LocallyCompactSpace (v.adicCompletion K) :=
    adic_completion_locallyCompact (K := K) v
  have hO : Fact (∀ v : HeightOneSpectrum (𝓞 K),
      IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K))) :=
    ⟨fun _ => Valued.isOpen_valuationSubring _⟩
  unfold FiniteAdeleRing
  exact RestrictedProduct.locallyCompactSpace_of_addGroup
    (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
    (B := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletionIntegers K)
    (hBopen := hO) (Filter.Eventually.of_forall fun v => isCompact_iff_compactSpace.mpr (hC v))

/-- Local compactness of the entire adele ring, with no imported gap in the residue field. -/
theorem number_field_adeles_locallyCompact (K : Type*) [Field K] [NumberField K] :
    LocallyCompactSpace (AdeleRing (𝓞 K) K) := by
  have hF := finite_adeles_locallyCompact K
  unfold AdeleRing
  exact Prod.locallyCompactSpace _ _

end Matrices
