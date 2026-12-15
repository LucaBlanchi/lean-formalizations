module

public import Matrices.AdelicAdditiveCell
public import Mathlib.Topology.Algebra.Group.Quotient

@[expose] public section

namespace Matrices
open IsDedekindDomain NumberField MeasureTheory
open scoped Classical
noncomputable section

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [NumberField K]
  [Algebra R K] [IsFractionRing R K] [IsIntegralClosure R ℤ K]

omit [NumberField K] [IsIntegralClosure R ℤ K] in
theorem additiveIntegralMap_embedding :
    Topology.IsOpenEmbedding (additiveIntegralMap R K) := by
  exact RestrictedProduct.isOpenEmbedding_structureMap
    (fun v : HeightOneSpectrum R => Valued.isOpen_valuationSubring (v.adicCompletion K))

omit [NumberField K] [IsIntegralClosure R ℤ K] in
theorem additiveIntegralMap_compact [Infinite R] [Ring.HasFiniteQuotients R] :
    IsCompact (Set.range (additiveIntegralMap R K)) := by
  have hc (v : HeightOneSpectrum R) : CompactSpace (v.adicCompletionIntegers K) :=
    adic_integer_compact (K := K) v
  have h : CompactSpace (∀ v : HeightOneSpectrum R, v.adicCompletionIntegers K) := Pi.compactSpace
  simpa only [Set.image_univ] using isCompact_univ.image (additiveIntegralMap_embedding R K).continuous

omit [IsIntegralClosure R ℤ K] in
theorem additiveAdeleCell_compact [Infinite R] [Ring.HasFiniteQuotients R] :
    IsCompact (closure (additiveAdeleCell R K)) := by
  have ht : T2Space (FiniteAdeleRing R K) := by
    unfold FiniteAdeleRing
    apply RestrictedProduct.instT2Space
  have hc := additiveIntegralMap_compact R K
  change IsCompact (closure (additiveInfinityCell K ×ˢ Set.range (additiveIntegralMap R K)))
  rw [closure_prod_eq,hc.isClosed.closure_eq]
  exact (additiveInfinityCell_compact K).prod hc

omit [IsIntegralClosure R ℤ K] in
theorem additiveAdeleCell_measurable [MeasurableSpace (AdeleRing R K)]
    [OpensMeasurableSpace (AdeleRing R K)] : MeasurableSet (additiveAdeleCell R K) := by
  have hf : Continuous (fun x : AdeleRing R K => x.1) := continuous_fst
  have hg : Continuous (fun x : AdeleRing R K => x.2) := continuous_snd
  exact (((additiveInfinityHomeomorph K).continuous.comp hf).measurable
    (ZSpan.fundamentalDomain_measurableSet (mixedEmbedding.latticeBasis K))).inter
    (((additiveIntegralMap_embedding R K).isOpen_range.preimage hg).measurableSet)

theorem additiveAdeleCell_fundamental [MeasurableSpace (AdeleRing R K)]
    [OpensMeasurableSpace (AdeleRing R K)] (μ : Measure (AdeleRing R K)) :
    IsAddFundamentalDomain (AdeleRing.principalSubgroup R K) (additiveAdeleCell R K) μ :=
  exactCell_fundamental (additive_adele_exact R K) (additiveAdeleCell_measurable R K) μ

theorem additive_principal_discrete :
    DiscreteTopology (AdeleRing.principalSubgroup R K) := by
  let L := mixedEmbedding.integerLattice K
  obtain ⟨U,ho,hu⟩ := (isOpen_induced_iff (f := ((↑) : L → mixedEmbedding.mixedSpace K))).mp
    (isOpen_discrete ({0} : Set L))
  have hz : (0 : mixedEmbedding.mixedSpace K) ∈ U := by
    change (0 : L) ∈ ((↑) : L → mixedEmbedding.mixedSpace K) ⁻¹' U
    rw [hu];rfl
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace K
  let Γ := AdeleRing.principalSubgroup R K
  have hf : Continuous (fun x : Γ => x.val.1) := continuous_fst.comp continuous_subtype_val
  have hg : Continuous (fun x : Γ => x.val.2) := continuous_snd.comp continuous_subtype_val
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  have he : ({0} : Set Γ) = (fun x : Γ => e x.val.1) ⁻¹' U ∩
      (fun x : Γ => x.val.2) ⁻¹' Set.range (additiveIntegralMap R K) := by
    ext x
    constructor
    · rintro rfl
      exact ⟨by change e 0 ∈ U; rwa [map_zero],⟨0,map_zero _⟩⟩
    · rintro ⟨h₁,h₂⟩
      obtain ⟨_,x,rfl⟩ := x
      obtain ⟨a,rfl⟩ := (additive_finite_integral_iff R K x).mp h₂
      change e (algebraMap K (InfiniteAdeleRing K) (a:K)) ∈ U at h₁
      rw [← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp] at h₁
      let z : L := ⟨mixedEmbedding K (a:K),a,rfl⟩
      have hh : z ∈ ((↑) : L → mixedEmbedding.mixedSpace K) ⁻¹' U := h₁
      rw [hu,Set.mem_singleton_iff] at hh
      have h₀ : (a:K) = 0 := (mixedEmbedding_injective K)
        ((congrArg Subtype.val hh).trans (map_zero _).symm)
      exact Subtype.ext (show algebraMap K (AdeleRing R K) (a:K) = 0 by rw [h₀,map_zero])
  rw [he]
  exact (ho.preimage ((additiveInfinityHomeomorph K).continuous.comp hf)).inter
    ((additiveIntegralMap_embedding R K).isOpen_range.preimage hg)

end
end Matrices
