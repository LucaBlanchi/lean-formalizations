module

public import Matrices.IntegralVectorProbability
public import Mathlib.MeasureTheory.Group.LIntegral
public import Matrices.CentralizerLocalBound

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory
open scoped ENNReal Classical
noncomputable section

theorem centralizer_probability_eq {A : Type*} [AddCommGroup A] [MeasurableSpace A] [MeasurableAdd₂ A]
    (μ ν : Measure A) [μ.IsAddLeftInvariant] [ν.IsAddLeftInvariant]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : μ = ν := by
  ext S hS
  let f := S.indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hS
  have he := lintegral_lintegral_swap (μ:=μ) (ν:=ν)
    (f:=fun x y => f (x+y)) (hf.comp (measurable_fst.add measurable_snd)).aemeasurable
  simp_rw [lintegral_add_left_eq_self] at he
  have ht (y : A) : (∫⁻ x, f (x+y) ∂μ) = ∫⁻ x, f x ∂μ := by
    simp_rw [add_comm _ y]
    exact lintegral_add_left_eq_self _ _
  simp_rw [ht,lintegral_const,measure_univ,mul_one] at he
  simpa only [f,lintegral_indicator hS,lintegral_one,Measure.restrict_apply_univ] using he.symm

variable (K : Type*) [Field K] [NumberField K]
local instance centralizer_places_countable : Countable (HeightOneSpectrum (𝓞 K)) :=
  finite_places_countable (𝓞 K) K

theorem centralizer_marginal (v : HeightOneSpectrum (𝓞 K))
    (S : Set (v.adicCompletion K)) (hS : MeasurableSet S) (hi : S ⊆ v.adicCompletionIntegers K) :
    additiveFiniteHaar (𝓞 K) K {x | x ∈ (additiveIntegralMap (𝓞 K) K).range ∧ x v ∈ S}
      = localAdditiveHaar K v S := by
  let m := (integralFiniteMap K).toAddMonoidHom
  have hm : MeasurableEmbedding m := (integralFiniteMap_openEmbedding K).measurableEmbedding
  let μ := (additiveFiniteHaar (𝓞 K) K).comap m
  have hμ : μ.IsAddLeftInvariant := embeddedAdditive_leftInvariant _ m hm
  have hμ' : IsProbabilityMeasure μ :=
    embeddedAdditive_probability _ m hm (additiveFiniteHaar_integral (𝓞 K) K)
  let f : IntegralAdeles K →+ v.adicCompletionIntegers K :=
    ⟨⟨fun x => x v,rfl⟩,fun _ _ => rfl⟩
  have hf : Measurable f := measurable_pi_apply v
  have hs : Function.Surjective f := fun y => ⟨Pi.single v y, by change (Pi.single v y : IntegralAdeles K) v = y; simp⟩
  have hv : (μ.map f).IsAddLeftInvariant := isAddLeftInvariant_map f.toAddHom hf hs
  have hv' : IsProbabilityMeasure (μ.map f) := ⟨by rw [Measure.map_apply hf MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  let j := (v.adicCompletionIntegers K).toSubring.subtype.toAddMonoidHom
  have hj : MeasurableEmbedding j := MeasurableEmbedding.subtype_coe
    (Valued.isOpen_valuationSubring (v.adicCompletion K)).measurableSet
  let ν := (localAdditiveHaar K v).comap j
  have hν : ν.IsAddLeftInvariant := embeddedAdditive_leftInvariant _ j hj
  have hν' : IsProbabilityMeasure ν := embeddedAdditive_probability _ j hj
    (by change localAdditiveHaar K v (Set.range Subtype.val) = 1
        rw [Subtype.range_val]; exact localAdditiveHaar_integer K v)
  have he := congrArg (fun M : Measure (v.adicCompletionIntegers K) => M (j ⁻¹' S))
    (centralizer_probability_eq (μ.map f) ν)
  dsimp only [ν] at he
  rw [Measure.map_apply hf (hj.measurable hS),hj.comap_apply,Set.image_preimage_eq_of_subset
    (show S ⊆ Set.range j from fun x hx => ⟨⟨x,hi hx⟩,rfl⟩)] at he
  rw [← he,show μ = (additiveFiniteHaar (𝓞 K) K).comap m from rfl,hm.comap_apply]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨y,rfl⟩,hy⟩
    exact ⟨y,hy,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨⟨y,rfl⟩,hy⟩
end
end Matrices

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped ENNReal NNReal Classical
noncomputable section

variable {K : Type*} [Field K] [NumberField K]

def centralizerEvalUnit (v : HeightOneSpectrum (𝓞 K)) :
    (AdeleRing (𝓞 K) K)ˣ →* (v.adicCompletion K)ˣ :=
  Units.map (additiveEval (.inr v)).toMonoidHom

theorem centralizer_single_integral (z : (AdeleRing (𝓞 K) K)ˣ)
    (v : HeightOneSpectrum (𝓞 K))
    (ha : z.val.1 = 1) (hf : ∀ w, w ≠ v → z.val.2 w = 1)
    (hi : z.val.2 v ∈ v.adicCompletionIntegers K) :
    adelicScalarModule z = localAdicModule K v (centralizerEvalUnit v z) := by
  let c := centralizerEvalUnit v z
  let S := scalarAddEquiv c '' (v.adicCompletionIntegers K : Set (v.adicCompletion K))
  have hs : MeasurableSet S := ((localIntegerPositive K v).isCompact'.image
    (scalarAddEquiv_continuous c)).measurableSet
  have ht : S ⊆ v.adicCompletionIntegers K := by
    rintro _ ⟨x,hx,rfl⟩
    exact mul_mem hi hx
  let B := {x : FiniteAdeleRing (𝓞 K) K | x ∈ (additiveIntegralMap (𝓞 K) K).range ∧ x v ∈ S}
  have he : (fun x => z.val * x) '' additiveAdeleCell (𝓞 K) K =
      {x : AdeleRing (𝓞 K) K | x.1 ∈ additiveInfinityCell K ∧ x.2 ∈ B} := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      have hh : z.val.2 ∈ (additiveIntegralMap (𝓞 K) K).range :=
        additive_finite_membership.mpr (by
          intro w
          by_cases h : w = v
          · subst w;exact hi
          rw [hf w h]
          exact one_mem _)
      refine ⟨?_,(additiveIntegralMap (𝓞 K) K).range.mul_mem hh hy.2,
        ⟨y.2 v,additive_finite_membership.mp hy.2 v,rfl⟩⟩
      change z.val.1 * y.1 ∈ additiveInfinityCell K
      rw [ha,one_mul]
      exact hy.1
    rintro ⟨hx,hf',y,hy,hy'⟩
    refine ⟨z.inv*x,⟨?_,additive_finite_membership.mpr ?_⟩,by dsimp only; rw [←mul_assoc,z.val_inv,one_mul]⟩
    · have h : z.inv.1 * z.val.1 = 1 := congrArg Prod.fst z.inv_val
      rw [ha,mul_one] at h
      change z.inv.1*x.1 ∈ additiveInfinityCell K
      rwa [h,one_mul]
    intro w
    have h : z.inv.2 w * z.val.2 w = 1 := congrArg (fun t : AdeleRing (𝓞 K) K => t.2 w) z.inv_val
    change z.inv.2 w * x.2 w ∈ w.adicCompletionIntegers K
    by_cases hw : w = v
    · subst w
      change z.val.2 v*y = x.2 v at hy'
      rwa [←hy',←mul_assoc,h,one_mul]
    rw [hf w hw,mul_one] at h
    rw [h,one_mul]
    exact additive_finite_membership.mp hf' w
  rw [adelicScalarModule_apply,he,additiveAdeleHaar_rectangle,additiveArchHaar_cell,
      ← mul_assoc,ENNReal.inv_mul_cancel (adelicSqrtDiscr_ne_zero K)
      (adelicSqrtDiscr_ne_top K),one_mul,centralizer_marginal K v S hs ht]
  rfl
end
end Matrices

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped ENNReal NNReal Classical
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem centralizer_single (z : (AdeleRing (𝓞 K) K)ˣ)
    (v : HeightOneSpectrum (𝓞 K))
    (ha : z.val.1 = 1) (hf : ∀ w, w ≠ v → z.val.2 w = 1) :
    adelicScalarModule z = localAdicModule K v (centralizerEvalUnit v z) := by
  by_cases hi : z.val.2 v ∈ v.adicCompletionIntegers K
  · exact centralizer_single_integral z v ha hf hi
  have he (w : HeightOneSpectrum (𝓞 K)) : z.inv.2 w * z.val.2 w = 1 :=
    congrArg (fun t : AdeleRing (𝓞 K) K => t.2 w) z.inv_val
  have hi' : z.inv.2 v ∈ v.adicCompletionIntegers K := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers] at hi ⊢
    have hu := congrArg Valued.v (he v)
    rw [map_mul,map_one] at hu
    exact (le_mul_of_one_le_right bot_le (le_of_not_ge hi)).trans_eq hu
  have ha' : z.inv.1 = 1 := by
    have h : z.inv.1 * z.val.1 = 1 := congrArg Prod.fst z.inv_val
    rwa [ha,mul_one] at h
  have hf' (w) (h : w ≠ v) : z.inv.2 w = 1 := by
    have hew := he w
    rwa [hf w h,mul_one] at hew
  have hh := centralizer_single_integral z⁻¹ v ha' hf' hi'
  apply mul_right_cancel₀ (localAdicModule_pos K v (centralizerEvalUnit v z⁻¹)).ne'
  rw [← hh,← map_mul,mul_inv_cancel,map_one,hh,←map_mul,←map_mul,mul_inv_cancel,map_one,map_one]

end
end Matrices
