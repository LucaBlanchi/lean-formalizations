module

public import Matrices.FiniteIdelesRestricted
public import Matrices.RestrictedHaarCylinder

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain Topology Filter MeasureTheory
open scoped Classical
noncomputable section

variable (K : Type*) [Field K] [NumberField K]
local instance idelesPlaces_countable : Countable (HeightOneSpectrum (𝓞 K)) := finite_places_countable (𝓞 K) K

abbrev RestrictedIdeles := RestrictedProduct (fun v : HeightOneSpectrum (𝓞 K) => AdicUnit K v)
  (fun v => (adicUnitCompact K v : Set (AdicUnit K v))) cofinite

instance restrictedIdeles_open : Fact (∀ v : HeightOneSpectrum (𝓞 K),
    IsOpen (adicUnitCompact K v : Set (AdicUnit K v))) := ⟨fun v => (adicUnitCompact_compact_open K v).2⟩

instance restrictedIdeles_measurable : MeasurableSpace (RestrictedIdeles K) := borel _
instance restrictedIdeles_borel : BorelSpace (RestrictedIdeles K) := ⟨rfl⟩
instance restrictedIdeles_secondCountable : SecondCountableTopology (RestrictedIdeles K) :=
  (finiteIdelesRestricted K).symm.isEmbedding.secondCountableTopology

def restrictedIdelesHaar : Measure (RestrictedIdeles K) :=
  Measure.map (finiteIdelesRestricted K) (finiteIdelesHaar K)

instance restrictedIdelesHaar_haar : (restrictedIdelesHaar K).IsHaarMeasure :=
  (finiteIdelesRestricted K).isHaarMeasure_map _

 theorem restrictedIdelesHaar_standard :
    restrictedIdelesHaar K {g : RestrictedIdeles K | ∀ v, g v ∈ adicUnitCompact K v} = 1 := by
  have hs : MeasurableSet {g : RestrictedIdeles K | ∀ v, g v ∈ adicUnitCompact K v} :=
    (RestrictedProduct.isOpen_forall_mem (fun v => (adicUnitCompact_compact_open K v).2)).measurableSet
  have hm : Measurable (fun x : FiniteIdeles K => finiteIdelesRestricted K x) :=
    (finiteIdelesRestricted K).continuous_toFun.measurable
  rw [restrictedIdelesHaar,Measure.map_apply hm hs]
  have he : (finiteIdelesRestricted K) ⁻¹' {g : RestrictedIdeles K | ∀ v, g v ∈ adicUnitCompact K v} =
      (integralIdeles K : Set (FiniteIdeles K)) := by
    ext x
    exact (finiteIdelesRestricted_integral K x).symm
  rw [he,finiteIdelesHaar_integral]

local instance idelesCylinderSubgroup_borel (v : HeightOneSpectrum (𝓞 K)) :
    BorelSpace (adicUnitCompact K v) :=
  inferInstanceAs (BorelSpace {x : AdicUnit K v // x ∈ adicUnitCompact K v})
local instance idelesCylinderSubgroup_secondCountable (v : HeightOneSpectrum (𝓞 K)) :
    SecondCountableTopology (adicUnitCompact K v) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology
local instance idelesCylinderTail_borel (S : Finset (HeightOneSpectrum (𝓞 K))) :
    BorelSpace (RestrictedTail (fun v => AdicUnit K v) (adicUnitCompact K) S) := by
  change BorelSpace (∀ v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}, adicUnitCompact K v.val)
  infer_instance

 theorem restrictedIdeles_cylinder (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (restrictedIdelesHaar K).comap (restrictedProductChart (fun v => AdicUnit K v) (adicUnitCompact K) S) =
      (Measure.pi (fun v : S => adicUnitHaar K v.val)).prod
        (compactGroupHaar (RestrictedTail (fun v => AdicUnit K v) (adicUnitCompact K) S)) := by
  exact restricted_haar_cylinder (fun v => AdicUnit K v) (adicUnitCompact K)
    (fun v => (adicUnitCompact_compact_open K v).2) S (restrictedIdelesHaar K)
    (adicUnitHaar K) (adicUnitHaar_compact K) (restrictedIdelesHaar_standard K)

end
end Matrices
