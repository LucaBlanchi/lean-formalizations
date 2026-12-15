module

public import Matrices.AdelicAdditiveLattice
public import Mathlib.MeasureTheory.Measure.Haar.Basic

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory
open scoped Classical
noncomputable section

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [NumberField K]
  [Algebra R K] [IsFractionRing R K]

instance infiniteAdele_measurable : MeasurableSpace (InfiniteAdeleRing K) := borel _
instance infiniteAdele_borel : BorelSpace (InfiniteAdeleRing K) := ⟨rfl⟩
instance finiteAdele_measurable : MeasurableSpace (FiniteAdeleRing R K) := borel _
instance finiteAdele_borel : BorelSpace (FiniteAdeleRing R K) := ⟨rfl⟩

instance infiniteAdele_secondCountable : SecondCountableTopology (InfiniteAdeleRing K) :=
  (additiveInfinityHomeomorph K).isEmbedding.secondCountableTopology

instance adele_measurable : MeasurableSpace (AdeleRing R K) :=
  inferInstanceAs (MeasurableSpace (InfiniteAdeleRing K × FiniteAdeleRing R K))

instance adele_borel : BorelSpace (AdeleRing R K) := by
  unfold AdeleRing
  exact Prod.borelSpace

instance finiteAdele_sigmaCompact [Infinite R] [Ring.HasFiniteQuotients R] :
    SigmaCompactSpace (FiniteAdeleRing R K) := by
  have hK : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  let f := algebraMap K (FiniteAdeleRing R K)
  let U := Set.range (additiveIntegralMap R K)
  have he : (Set.univ : Set (FiniteAdeleRing R K)) =
      ⋃ a : K, (fun x => x+f a) '' U := by
    refine (Set.eq_univ_iff_forall.mpr fun x => ?_).symm
    obtain ⟨b,hb⟩ := additive_finite_approx x
    exact Set.mem_iUnion.mpr ⟨b,x-f b,hb,sub_add_cancel _ _⟩
  rw [← isSigmaCompact_univ_iff,he]
  exact isSigmaCompact_iUnion_of_isCompact _ (fun _ => (additiveIntegralMap_compact R K).image
    (continuous_id.add continuous_const))

instance adele_sigmaCompact [Infinite R] [Ring.HasFiniteQuotients R] :
    SigmaCompactSpace (AdeleRing R K) := by
  unfold AdeleRing
  exact inferInstanceAs (SigmaCompactSpace (InfiniteAdeleRing K × FiniteAdeleRing R K))

def additiveFinitePositive [Infinite R] [Ring.HasFiniteQuotients R] :
    PositiveCompacts (FiniteAdeleRing R K) where
  carrier := Set.range (additiveIntegralMap R K)
  isCompact' := additiveIntegralMap_compact R K
  interior_nonempty' := by
    rw [(additiveIntegralMap_embedding R K).isOpen_range.interior_eq]
    exact ⟨0,0,map_zero _⟩

def additiveFiniteHaar [Infinite R] [Ring.HasFiniteQuotients R] :
    Measure (FiniteAdeleRing R K) := Measure.addHaarMeasure (additiveFinitePositive R K)

omit [NumberField K] in
theorem additiveFiniteHaar_integral [Infinite R] [Ring.HasFiniteQuotients R] :
    additiveFiniteHaar R K (Set.range (additiveIntegralMap R K)) = 1 :=
  Measure.addHaarMeasure_self

instance additiveFiniteHaar_haar [Infinite R] [Ring.HasFiniteQuotients R] :
    (additiveFiniteHaar R K).IsAddHaarMeasure := by
  unfold additiveFiniteHaar
  infer_instance

end
end Matrices
