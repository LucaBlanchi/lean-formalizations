module

public import Matrices.AdelicAdditiveNull

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain MeasureTheory Topology Filter
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped Classical Pointwise
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem additiveSingle_continuous {ι : Type*} {B : ι → Type*}
    [∀ i, Zero (B i)] [∀ i, TopologicalSpace (B i)] (i : ι) :
    Continuous (fun x : B i => (Pi.single i x : ∀ j, B j)) := by
  apply continuous_pi
  intro j
  by_cases h : j=i
  · subst j; simp only [Pi.single_eq_same];exact continuous_id
  · simp only [Pi.single_eq_of_ne h]
    exact continuous_const

theorem additiveFinite_nonzero (a : Fin n) (v : HeightOneSpectrum (𝓞 K)) :
    ∀ᵐ x ∂adelicVectorHaar K n, (x a).2 v ≠ 0 := by
  let f : AdeleRing (𝓞 K) K →+ v.adicCompletion K :=
    ⟨⟨fun x => x.2 v,rfl⟩,fun _ _ => rfl⟩
  let p (x : v.adicCompletionIntegers K) : AdeleRing (𝓞 K) K :=
    (0,additiveIntegralMap (𝓞 K) K (Pi.single v x))
  apply additiveCoordinate_null a f _ p
  · exact continuous_const.prodMk ((additiveIntegralMap_embedding (𝓞 K) K).continuous.comp
      (additiveSingle_continuous (B:=fun w : HeightOneSpectrum (𝓞 K) => ↥(w.adicCompletionIntegers K)) v))
  · simp [p];rfl
  · intro x hx
    apply Subtype.ext
    change ((Pi.single v x : IntegralAdeles K) v).val = 0 at hx
    rwa [Pi.single_eq_same] at hx
  · intro h
    have hh := finite_of_compact_of_discrete (X := v.adicCompletionIntegers K)
    have hi : Infinite (v.adicCompletionIntegers K) :=
      Infinite.of_injective (fun a : 𝓞 K =>
        (⟨algebraMap K (v.adicCompletion K) (a:K),v.coe_algebraMap_mem (𝓞 K) K a⟩ :
          v.adicCompletionIntegers K)) (by
            intro a b hab
            exact Subtype.ext ((algebraMap K (v.adicCompletion K)).injective
              (congrArg Subtype.val hab)))
    exact not_finite (v.adicCompletionIntegers K)
  · exact (RestrictedProduct.continuous_eval v).comp continuous_snd

theorem additiveInfinite_nonzero (a : Fin n) (v : InfinitePlace K) :
    ∀ᵐ x ∂adelicVectorHaar K n, (x a).1 v ≠ 0 := by
  let f : AdeleRing (𝓞 K) K →+ v.Completion :=
    ⟨⟨fun x => x.1 v,rfl⟩,fun _ _ => rfl⟩
  let p (x : v.Completion) : AdeleRing (𝓞 K) K := (Pi.single v x,0)
  apply additiveCoordinate_null a f _ p
  · exact (additiveSingle_continuous v).prodMk continuous_const
  · simp [p];rfl
  · intro x hx
    change (Pi.single v x : InfiniteAdeleRing K) v = 0 at hx
    rwa [Pi.single_eq_same] at hx
  · intro h
    by_cases hv : IsReal v
    · have h' := (isometryEquivRealOfIsReal hv).toHomeomorph.discreteTopology
      exact not_isOpen_singleton (0:ℝ) (isOpen_discrete _)
    · have h' := (isometryEquivComplexOfIsComplex (not_isReal_iff_isComplex.mp hv)).toHomeomorph.discreteTopology
      exact not_isOpen_singleton (0:ℂ) (isOpen_discrete _)
  · exact (continuous_apply v).comp continuous_fst

end
end Matrices
