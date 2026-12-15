module

public import Matrices.AdelicResidueFinite
public import Matrices.AdelicAdditiveCountable
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain
noncomputable section

variable (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

def completionResidueEquiv : (𝓞 K ⧸ v.asIdeal) ≃+*
    IsLocalRing.ResidueField (v.adicCompletionIntegers K) := by
  have e : (𝓞 K ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.valuation K).integer := by
    have e0 := (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal
      (HeightOneSpectrum.valuationSubringAtPrime K v)).toRingEquiv
    rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring] at e0
    exact e0
  exact e.trans (RingEquiv.ofBijective
    (IsLocalRing.ResidueField.map (completionIntegerMap (K:=K) v))
      ⟨RingHom.injective _,completionResidue_map_surjective (K:=K) v⟩)

 theorem completionResidue_card :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = v.asIdeal.absNorm :=
  Nat.card_congr (completionResidueEquiv K v).symm.toEquiv

end
end Matrices
