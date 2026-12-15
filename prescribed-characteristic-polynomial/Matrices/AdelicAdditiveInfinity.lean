module

public import Matrices.AdelicIntegralCompact
public import Matrices.BasisCell
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic

@[expose] public section

namespace Matrices
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped Classical
noncomputable section

variable (K : Type*) [Field K] [NumberField K]

omit [NumberField K] in
def additiveInfinityHomeomorph : InfiniteAdeleRing K ≃ₜ mixedEmbedding.mixedSpace K where
  toEquiv := (InfiniteAdeleRing.ringEquiv_mixedSpace K).toEquiv
  continuous_toFun := by
    exact (continuous_pi fun v : {v : InfinitePlace K // IsReal v} =>
      (isometry_extensionEmbeddingOfIsReal v.2).continuous.comp (continuous_apply v.val)).prodMk
      (continuous_pi fun v : {v : InfinitePlace K // IsComplex v} =>
        (isometry_extensionEmbedding v.val).continuous.comp (continuous_apply v.val))
  continuous_invFun := by
    let e := InfiniteAdeleRing.ringEquiv_mixedSpace K
    apply continuous_pi
    intro v
    by_cases h : IsReal v
    · apply (isometry_extensionEmbeddingOfIsReal h).isEmbedding.isInducing.continuous_iff.mpr
      have hh : (fun x => extensionEmbeddingOfIsReal h (e.symm x v)) =
          (fun x : mixedEmbedding.mixedSpace K => x.1 ⟨v,h⟩) := by
        funext x
        exact congrArg (fun y => y.1 ⟨v,h⟩) (e.apply_symm_apply x)
      change Continuous (fun x => extensionEmbeddingOfIsReal h (e.symm x v))
      rw [hh]
      exact (continuous_apply _).comp continuous_fst
    · have h' := not_isReal_iff_isComplex.mp h
      apply (isometry_extensionEmbedding v).isEmbedding.isInducing.continuous_iff.mpr
      have hh : (fun x => extensionEmbedding v (e.symm x v)) =
          (fun x : mixedEmbedding.mixedSpace K => x.2 ⟨v,h'⟩) := by
        funext x
        exact congrArg (fun y => y.2 ⟨v,h'⟩) (e.apply_symm_apply x)
      change Continuous (fun x => extensionEmbedding v (e.symm x v))
      rw [hh]
      exact (continuous_apply _).comp continuous_snd

def additiveInfinityCell : Set (InfiniteAdeleRing K) :=
  additiveInfinityHomeomorph K ⁻¹' ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis K)

theorem additiveInfinityCell_compact :
    IsCompact (closure (additiveInfinityCell K)) := by
  have hc := (ZSpan.fundamentalDomain_isBounded (mixedEmbedding.latticeBasis K)).isCompact_closure
  rw [additiveInfinityCell,← (additiveInfinityHomeomorph K).preimage_closure]
  exact (additiveInfinityHomeomorph K).isCompact_preimage.mpr hc

theorem additiveInfinityCell_exact (x : InfiniteAdeleRing K) :
    ∃! a : 𝓞 K, algebraMap K (InfiniteAdeleRing K) (a:K) + x ∈ additiveInfinityCell K := by
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace K
  have hh := basis_exactCell (mixedEmbedding.latticeBasis K)
  rw [mixedEmbedding.span_latticeBasis] at hh
  obtain ⟨z,hz,hu⟩ := hh (e x)
  obtain ⟨a,ha⟩ := z.property
  change mixedEmbedding K (a:K) = z.val at ha
  have he (b : 𝓞 K) :
      algebraMap K (InfiniteAdeleRing K) (b:K) + x ∈ additiveInfinityCell K ↔
      mixedEmbedding K (b:K) + e x ∈ ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis K) := by
    change e (algebraMap K (InfiniteAdeleRing K) (b:K) + x) ∈ ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis K) ↔ _
    rw [map_add,InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
  refine ⟨a,(he a).mpr (by rw [ha];exact hz),?_⟩
  intro b hb
  have h := hu ⟨mixedEmbedding K (b:K),b,rfl⟩ ((he b).mp hb)
  exact RingOfIntegers.coe_injective ((mixedEmbedding_injective K)
    ((congrArg Subtype.val h).trans ha.symm))

end
end Matrices
