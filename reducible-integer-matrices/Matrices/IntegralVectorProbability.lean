module

public import Matrices.EmbeddedAdditiveProbability
public import Matrices.LocalAdicHaar
public import Matrices.AdelicAdditiveIntegral

@[expose] public section

namespace Matrices
open Set MeasureTheory NumberField IsDedekindDomain Topology
open scoped ENNReal
noncomputable section

variable (K : Type*) [Field K] [NumberField K] (a : ℕ)
local instance finitePlaces_countable : Countable (HeightOneSpectrum (𝓞 K)) :=
  finite_places_countable (𝓞 K) K

def integralVectorMap : (Fin a → IntegralAdeles K) →+ (Fin a → FiniteAdeleRing (𝓞 K) K) where
  toFun x i := integralFiniteMap K (x i)
  map_zero' := funext (fun _ => map_zero (integralFiniteMap K))
  map_add' x y := funext (fun i => map_add (integralFiniteMap K) (x i) (y i))

 theorem integralVectorMap_openEmbedding : Topology.IsOpenEmbedding (integralVectorMap K a) :=
  IsOpenEmbedding.piMap fun _ : Fin a => integralFiniteMap_openEmbedding K

 theorem integralVectorMap_measurableEmbedding : MeasurableEmbedding (integralVectorMap K a) :=
  (integralVectorMap_openEmbedding K a).measurableEmbedding

 theorem integralVectorMap_range : range (integralVectorMap K a) =
    Set.pi univ (fun _ : Fin a => range (integralFiniteMap K)) := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩ i _
    exact ⟨z i,rfl⟩
  · intro h
    choose z hz using fun i => h i (mem_univ i)
    exact ⟨z,funext hz⟩

def integralVectorMeasure : Measure (Fin a → IntegralAdeles K) :=
  (Measure.pi (fun _ : Fin a => additiveFiniteHaar (𝓞 K) K)).comap (integralVectorMap K a)

instance integralVectorMeasure_invariant : (integralVectorMeasure K a).IsAddLeftInvariant :=
  embeddedAdditive_leftInvariant _ (integralVectorMap K a)
    (integralVectorMap_measurableEmbedding K a)

instance integralVectorMeasure_probability : IsProbabilityMeasure (integralVectorMeasure K a) := by
  apply embeddedAdditive_probability _ (integralVectorMap K a)
    (integralVectorMap_measurableEmbedding K a)
  rw [integralVectorMap_range,Measure.pi_pi]
  have he : range (integralFiniteMap K) = range (additiveIntegralMap (𝓞 K) K) := rfl
  simp only [he,additiveFiniteHaar_integral,Finset.prod_const_one]

 theorem integralVectorMeasure_apply (S : Set (Fin a → IntegralAdeles K)) :
    integralVectorMeasure K a S =
      (Measure.pi (fun _ : Fin a => additiveFiniteHaar (𝓞 K) K)) (integralVectorMap K a '' S) :=
  (integralVectorMap_measurableEmbedding K a).comap_apply _ S

end
end Matrices
