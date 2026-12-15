module

public import Matrices.AdelicLocalCompact
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

namespace Matrices
open IsDedekindDomain NumberField Filter
noncomputable section

abbrev IntegralAdeles (K : Type*) [Field K] [NumberField K] :=
  ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletionIntegers K

instance integralCompletion_compact (K : Type*) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : CompactSpace (v.adicCompletionIntegers K) :=
  adic_integer_compact (K := K) v

instance integralAdeles_compact (K : Type*) [Field K] [NumberField K] :
    CompactSpace (IntegralAdeles K) := by
  apply Pi.compactSpace

def integralFiniteMap (K : Type*) [Field K] [NumberField K] :
    IntegralAdeles K →+* FiniteAdeleRing (𝓞 K) K where
  toFun := RestrictedProduct.structureMap
    (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
    (fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K))) cofinite
  map_zero' := by ext v; rfl
  map_one' := by ext v; rfl
  map_add' _ _ := by ext v; rfl
  map_mul' _ _ := by ext v; rfl

theorem integralFiniteMap_openEmbedding (K : Type*) [Field K] [NumberField K] :
    Topology.IsOpenEmbedding (integralFiniteMap K) := by
  exact RestrictedProduct.isOpenEmbedding_structureMap
    (fun v : HeightOneSpectrum (𝓞 K) => Valued.isOpen_valuationSubring (v.adicCompletion K))

theorem integralFiniteMap_compact_range (K : Type*) [Field K] [NumberField K] :
    IsCompact (Set.range (integralFiniteMap K)) :=
  by simpa only [Set.image_univ] using
    isCompact_univ.image (integralFiniteMap_openEmbedding K).continuous

end
end Matrices

namespace Matrices
open IsDedekindDomain NumberField
noncomputable section

def integralMatrixMap (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    Matrix (Fin n) (Fin n) (IntegralAdeles K) →+*
      Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 K) K) :=
  (integralFiniteMap K).mapMatrix

theorem integralMatrixMap_openEmbedding (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    Topology.IsOpenEmbedding (integralMatrixMap K n) := by
  exact (integralFiniteMap_openEmbedding K).matrix_map

theorem integralMatrixMap_compact_range (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    IsCompact (Set.range (integralMatrixMap K n)) := by
  have h : CompactSpace (Matrix (Fin n) (Fin n) (IntegralAdeles K)) := by
    change CompactSpace (Fin n → Fin n → IntegralAdeles K)
    infer_instance
  simpa only [Set.image_univ] using
    isCompact_univ.image (integralMatrixMap_openEmbedding K n).continuous

end
end Matrices
