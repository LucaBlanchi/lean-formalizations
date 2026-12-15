module

public import Matrices.FiniteUnitHaar
public import Matrices.RestrictedUnitsTopology
public import Matrices.AdicMultiplicativeHaar

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain Topology Filter
noncomputable section

variable (K : Type*) [Field K] [NumberField K]

def finiteIdelesRestricted : FiniteIdeles K ≃ₜ*
    RestrictedProduct (fun v : HeightOneSpectrum (𝓞 K) => AdicUnit K v)
      (fun v => (adicUnitCompact K v : Set (AdicUnit K v))) cofinite := by
  have hO : Fact (∀ v : HeightOneSpectrum (𝓞 K),
      IsOpen (((Valued.v.integer : Subring (v.adicCompletion K)).toSubmonoid) : Set (v.adicCompletion K))) :=
    ⟨fun v => Valued.isOpen_valuationSubring (v.adicCompletion K)⟩
  exact restrictedUnitsContinuousEquiv (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
    (fun v => (Valued.v.integer : Subring (v.adicCompletion K)).toSubmonoid)

 theorem finiteIdelesRestricted_integral (g : FiniteIdeles K) :
    g ∈ integralIdeles K ↔ ∀ v, finiteIdelesRestricted K g v ∈ adicUnitCompact K v := by
  change (g.val ∈ Set.range (integralFiniteMap K) ∧ g.inv ∈ Set.range (integralFiniteMap K)) ↔
    ∀ v : HeightOneSpectrum (𝓞 K), g.val v ∈ v.adicCompletionIntegers K ∧
      g.inv v ∈ v.adicCompletionIntegers K
  have he : Set.range (integralFiniteMap K) = Set.range (additiveIntegralMap (𝓞 K) K) := rfl
  rw [he,additive_finite_membership,additive_finite_membership]
  exact forall_and.symm

end
end Matrices
