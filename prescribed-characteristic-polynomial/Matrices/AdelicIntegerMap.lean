module

public import Matrices.AdelicDensity

@[expose] public section

namespace Matrices
open IsDedekindDomain
noncomputable section

variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)

def completionIntegerMap : (v.valuation K).integer →+* v.adicCompletionIntegers K :=
  RingHom.codRestrict ((algebraMap K (v.adicCompletion K)).comp
    (v.valuation K).integer.subtype) (v.adicCompletionIntegers K).toSubring (by
      intro x
      change Valued.v (algebraMap K (v.adicCompletion K) (x : K)) ≤ 1
      rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        HeightOneSpectrum.adicCompletion.valued_coe]
      exact x.property)

/-- The completion introduces no missing integral residue classes. -/
theorem completionIntegerMap_dense : DenseRange (completionIntegerMap (K := K) v) := by
  have hd := dense_completion_integer (K := K) v
  have he : Set.range (completionIntegerMap (K := K) v) =
      Set.range ((v.adicCompletionIntegers K : Set (v.adicCompletion K)).restrictPreimage
        (algebraMap K (v.adicCompletion K))) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨⟨y, (completionIntegerMap (K := K) v y).property⟩,rfl⟩
    · rintro ⟨y,hy⟩
      have hp : (v.valuation K) (y : K) ≤ 1 := by
        have h := y.property
        change Valued.v (algebraMap K (v.adicCompletion K) (y : K)) ≤ 1 at h
        simpa only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
          HeightOneSpectrum.adicCompletion.valued_coe, Algebra.algebraMap_self, RingHom.id_apply] using h
      exact ⟨⟨y,hp⟩,hy⟩
  rwa [denseRange_iff_closure_range, he, ← denseRange_iff_closure_range]

end
end Matrices

namespace Matrices
open IsDedekindDomain

variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)

/-- The embedding of valuation integers preserves and reflects units. -/
instance completionIntegerMap_local : IsLocalHom (completionIntegerMap (K := K) v) where
  map_nonunit x hx := by
    apply ((Valuation.integer.integers (v.valuation K)).isUnit_iff_valuation_eq_one).mpr
    change (v.valuation K) (x : K) = 1
    have h := ((Valuation.integer.integers (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ)))).isUnit_iff_valuation_eq_one).mp hx
    change Valued.v (algebraMap K (v.adicCompletion K) (x : K)) = 1 at h
    simpa only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      HeightOneSpectrum.adicCompletion.valued_coe, Algebra.algebraMap_self, RingHom.id_apply] using h

end Matrices
