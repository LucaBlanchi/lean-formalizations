module

public import Matrices.AdelicResidueFinite
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.Topology.Algebra.Valued.LocallyCompact

@[expose] public section

namespace Matrices
open IsDedekindDomain
open scoped Topology

variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)
  [Ring.HasFiniteQuotients R] [Infinite R]

theorem completionInteger_compact [Finite (R ⧸ v.asIdeal)] :
    CompactSpace (v.adicCompletionIntegers K) := by
  have hf : Finite (Valued.ResidueField (v.adicCompletion K)) :=
    completion_residue_finite (K := K) v
  have hc : CompleteSpace (v.adicCompletionIntegers K) :=
    (Valued.isClosed_valuationSubring (v.adicCompletion K)).isComplete.completeSpace_coe
  exact (Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField).mpr
    ⟨hc,inferInstanceAs (IsDiscreteValuationRing (v.adicCompletionIntegers K)),hf⟩

end Matrices

namespace Matrices
open IsDedekindDomain
open scoped Topology

variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)
  [Ring.HasFiniteQuotients R] [Infinite R]

theorem adic_integer_compact :
    CompactSpace (v.adicCompletionIntegers K) := by
  have hf : Finite (R ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  exact completionInteger_compact (K := K) v

theorem adic_completion_locallyCompact :
    LocallyCompactSpace (v.adicCompletion K) := by
  have hc : CompactSpace (v.adicCompletionIntegers K) := adic_integer_compact (K := K) v
  have hs : IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    isCompact_iff_compactSpace.mpr hc
  have hn : (v.adicCompletionIntegers K : Set (v.adicCompletion K)) ∈
      𝓝 (0 : v.adicCompletion K) :=
    (Valued.isOpen_valuationSubring (v.adicCompletion K)).mem_nhds (zero_mem _)
  exact hs.locallyCompactSpace_of_mem_nhds_of_addGroup hn

end Matrices
