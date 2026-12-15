module

public import Matrices.AdelicResidueTopology
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Norm

@[expose] public section

namespace Matrices
open IsDedekindDomain

variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)

theorem valuation_residue_finite [Finite (R ⧸ v.asIdeal)] :
    Finite (IsLocalRing.ResidueField (v.valuation K).integer) := by
  have h : Finite (IsLocalRing.ResidueField (HeightOneSpectrum.valuationSubringAtPrime K v)) := by
    change Finite ((HeightOneSpectrum.valuationSubringAtPrime K v) ⧸
      IsLocalRing.maximalIdeal (HeightOneSpectrum.valuationSubringAtPrime K v))
    exact Finite.of_equiv (R ⧸ v.asIdeal)
      (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal
        (HeightOneSpectrum.valuationSubringAtPrime K v)).toEquiv
  rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring] at h
  exact h

/-- The finite residue field needed for compactness is proved, not assumed for the completion. -/
theorem completion_residue_finite [Finite (R ⧸ v.asIdeal)] :
    Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
  have := valuation_residue_finite (K := K) v
  exact Finite.of_surjective _ (completionResidue_map_surjective (K := K) v)

end Matrices
