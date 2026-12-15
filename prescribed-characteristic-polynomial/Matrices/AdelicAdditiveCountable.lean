module

public import Matrices.AdelicAdditiveMeasure

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory
open scoped Classical
noncomputable section

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [NumberField K]
  [Algebra R K] [IsFractionRing R K]

include K in
theorem finite_places_countable : Countable (HeightOneSpectrum R) := by
  have hK : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  apply Set.countable_univ_iff.mp
  refine (Set.countable_iUnion (fun x : K => (HeightOneSpectrum.Support.finite R x).countable)).mono ?_
  intro v _
  obtain ⟨π,hπ⟩ := v.valuation_exists_uniformizer K
  refine Set.mem_iUnion.mpr ⟨π⁻¹,?_⟩
  change 1 < v.valuation K π⁻¹
  rw [map_inv₀,hπ,WithZero.exp_neg,inv_inv]
  simp

variable [Infinite R] [Ring.HasFiniteQuotients R]

theorem finite_adic_secondCountable (v : HeightOneSpectrum R) :
    SecondCountableTopology (v.adicCompletion K) := by
  have hK : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  have h : SeparableSpace (v.adicCompletion K) :=
    ⟨⟨Set.range (algebraMap K (v.adicCompletion K)),Set.countable_range _,
      HeightOneSpectrum.denseRange_algebraMap K v⟩⟩
  exact UniformSpace.secondCountable_of_separable _

instance finiteAdele_secondCountable : SecondCountableTopology (FiniteAdeleRing R K) := by
  have hK : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  have hR := finite_places_countable R K
  have hC := finite_adic_secondCountable R K
  have hS (v : HeightOneSpectrum R) : SecondCountableTopology (v.adicCompletionIntegers K) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let f (a : K) := (Homeomorph.addRight (algebraMap K (FiniteAdeleRing R K) a)) ∘ additiveIntegralMap R K
  have hf (a) : Topology.IsOpenEmbedding (f a) :=
    (Homeomorph.addRight _).isOpenEmbedding.comp (additiveIntegralMap_embedding R K)
  have hc (a) : SecondCountableTopology (Set.range (f a)) :=
    (hf a).isEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
  refine secondCountableTopology_of_countable_cover (fun a => (hf a).isOpen_range) ?_
  refine Set.eq_univ_iff_forall.mpr fun x => ?_
  obtain ⟨a,y,hy⟩ := additive_finite_approx x
  exact Set.mem_iUnion.mpr ⟨a,y,show additiveIntegralMap R K y +
    algebraMap K (FiniteAdeleRing R K) a = x by rw [hy,sub_add_cancel]⟩

instance adele_secondCountable : SecondCountableTopology (AdeleRing R K) := by
  unfold AdeleRing
  exact inferInstanceAs (SecondCountableTopology (InfiniteAdeleRing K × FiniteAdeleRing R K))

end
end Matrices
