module

public import Mathlib.Topology.LocalAtTarget
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.Topology.Algebra.Valued.ValuationTopology

@[expose] public section

namespace Matrices
open Set Topology

/-- Density survives restriction to an open subset of the target. -/
theorem dense_restrict_open {X Y : Type*} [TopologicalSpace Y]
    (f : X → Y) (hf : DenseRange f) {U : Set Y} (hU : IsOpen U) :
    DenseRange (U.restrictPreimage f) := by
  rw [denseRange_iff_closure_range, Set.range_restrictPreimage,
    ← hU.isOpenEmbedding_subtypeVal.isOpenMap.preimage_closure_eq_closure_preimage
      continuous_subtype_val]
  simp [hf.closure_range]

end Matrices

namespace Matrices
open IsDedekindDomain

/-- Integer points in a completion can be approximated by elements integral at that place. -/
theorem dense_completion_integer {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R) :
    DenseRange ((v.adicCompletionIntegers K : Set (v.adicCompletion K)).restrictPreimage
      (algebraMap K (v.adicCompletion K))) := by
  apply dense_restrict_open _ (HeightOneSpectrum.denseRange_algebraMap K v)
  exact Valued.isOpen_integer _

end Matrices
