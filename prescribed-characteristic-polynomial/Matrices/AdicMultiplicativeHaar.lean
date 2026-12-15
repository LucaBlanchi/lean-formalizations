module

public import Matrices.LocalNormalizedHaar
public import Matrices.PrimitiveFiniteSet

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain Topology MeasureTheory
noncomputable section

variable (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

abbrev AdicUnit := (v.adicCompletion K)ˣ

def adicUnitCompact : Subgroup (AdicUnit K v) :=
  (Valued.v.integer : Subring (v.adicCompletion K)).toSubmonoid.units

instance adicUnit_borel : BorelSpace (AdicUnit K v) :=
  units_borel_of_inducing _ Units.isEmbedding_val₀.isInducing

instance adicUnit_secondCountable : SecondCountableTopology (AdicUnit K v) := by
  have he : IsEmbedding (Units.val : AdicUnit K v → v.adicCompletion K) := Units.isEmbedding_val₀
  exact he.secondCountableTopology

instance adicUnit_locallyCompact : LocallyCompactSpace (AdicUnit K v) := by
  have he : IsOpenEmbedding (Units.val : AdicUnit K v → v.adicCompletion K) :=
    IsOpenUnits.isOpenEmbedding_unitsVal
  exact he.locallyCompactSpace

 theorem adicUnitCompact_compact_open :
    IsCompact (adicUnitCompact K v : Set (AdicUnit K v)) ∧
      IsOpen (adicUnitCompact K v : Set (AdicUnit K v)) := by
  have hc : IsCompact ((Valued.v.integer : Subring (v.adicCompletion K)) : Set (v.adicCompletion K)) :=
    isCompact_iff_compactSpace.mpr (adic_integer_compact (K:=K) v)
  exact compact_open_units _ hc (Valued.isOpen_valuationSubring (v.adicCompletion K))

instance adicUnitCompact_compact : CompactSpace (adicUnitCompact K v) :=
  isCompact_iff_compactSpace.mp (adicUnitCompact_compact_open K v).1

local instance adicIntegerResidue_fintype :
    Fintype (IsLocalRing.ResidueField (Valued.v.integer : Subring (v.adicCompletion K))) :=
  inferInstanceAs (Fintype (ResidueAt K v))

local instance adicIntegerResidue_measurable :
    MeasurableSpace (IsLocalRing.ResidueField (Valued.v.integer : Subring (v.adicCompletion K))) :=
  inferInstanceAs (MeasurableSpace (ResidueAt K v))
local instance adicIntegerResidue_singleton :
    MeasurableSingletonClass (IsLocalRing.ResidueField (Valued.v.integer : Subring (v.adicCompletion K))) :=
  inferInstanceAs (MeasurableSingletonClass (ResidueAt K v))
local instance adicIntegerResidue_add :
    MeasurableAdd (IsLocalRing.ResidueField (Valued.v.integer : Subring (v.adicCompletion K))) :=
  inferInstanceAs (MeasurableAdd (ResidueAt K v))

def adicUnitHaar : Measure (AdicUnit K v) :=
  localMultiplicativeHaar (localAdditiveHaar K v) (Valued.v.integer)
    (localAdditiveHaar_integer K v)

instance adicUnitHaar_haar : (adicUnitHaar K v).IsHaarMeasure :=
  localMultiplicativeHaar_isHaar (localAdditiveHaar K v) (Valued.v.integer)
    (localAdditiveHaar_integer K v) (Valued.isOpen_valuationSubring (v.adicCompletion K))

 theorem adicUnitHaar_compact : adicUnitHaar K v (adicUnitCompact K v) = 1 := by
  apply localMultiplicativeHaar_compact (localAdditiveHaar K v) (Valued.v.integer)
    (localAdditiveHaar_integer K v) (Valued.isOpen_valuationSubring (v.adicCompletion K))
  have hc : Continuous (fun x : v.adicCompletionIntegers K =>
      (IsLocalRing.residue _ x : ResidueAt K v)) := continuous_quot_mk
  exact hc.measurable

end
end Matrices
