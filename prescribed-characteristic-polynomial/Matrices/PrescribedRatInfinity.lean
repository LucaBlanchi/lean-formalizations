module

public import Matrices.AdelicAdditiveVolume

@[expose] public section

namespace Matrices.Prescribed
open NumberField InfinitePlace MeasureTheory IsDedekindDomain
open scoped Classical ENNReal
noncomputable section

abbrev RatReal := {w : InfinitePlace ℚ // IsReal w}
abbrev RatComplex := {w : InfinitePlace ℚ // IsComplex w}
local instance : Unique RatReal :=
  ⟨⟨⟨Rat.infinitePlace,Rat.isReal_infinitePlace⟩⟩,fun _ => Subsingleton.elim _ _⟩
local instance : IsEmpty RatComplex :=
  ⟨fun x => not_isReal_iff_isComplex.mpr x.2
    ((Subsingleton.elim Rat.infinitePlace x.val) ▸ Rat.isReal_infinitePlace)⟩

def ratMixed : mixedEmbedding.mixedSpace ℚ ≃+* ℝ where
  toFun x := x.1 (default : RatReal)
  invFun x := (fun _ => x,0)
  left_inv x := Prod.ext (funext fun i => congrArg x.1 (Subsingleton.elim _ i))
    (funext fun i => isEmptyElim i)
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def ratInfinity := (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).trans ratMixed

theorem ratInfinity_principal (x : ℚ) :
    ratInfinity (algebraMap ℚ (InfiniteAdeleRing ℚ) x) = (x : ℝ) := by
  change ((InfiniteAdeleRing.ringEquiv_mixedSpace ℚ (algebraMap ℚ _ x)).1
    (default : RatReal)) = _
  rw [← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp,mixedEmbedding.mixedEmbedding_apply_isReal]
  simp

theorem ratInfinity_continuous : Continuous ratInfinity :=
  (continuous_apply (default : RatReal)).comp
    (additiveInfinityHomeomorph ℚ).continuous.fst

theorem ratInfinity_symm_continuous : Continuous ratInfinity.symm :=
  (additiveInfinityHomeomorph ℚ).symm.continuous.comp
    ((continuous_pi fun _ => continuous_id).prodMk continuous_const)

theorem ratMixed_preserving : MeasurePreserving ratMixed (volume : Measure (mixedEmbedding.mixedSpace ℚ)) volume := by
  have hp : IsProbabilityMeasure (volume : Measure (RatComplex → ℂ)) := by
    constructor
    rw [volume_pi]
    exact Measure.pi_empty_univ _
  have h : MeasurePreserving (fun x : RatReal → ℝ => x default) volume volume := by
    convert! volume_preserving_funUnique RatReal ℝ using 1
    congr 2; exact Subsingleton.elim _ _
  exact h.comp
    (measurePreserving_fst (μ:=(volume : Measure (RatReal → ℝ))) (ν:=(volume : Measure (RatComplex → ℂ))))

theorem ratInfinity_preserving : MeasurePreserving ratInfinity (additiveArchHaar ℚ) volume := by
  refine ⟨ratInfinity_continuous.measurable,?_⟩
  have hc : nrComplexPlaces ℚ = 0 := Fintype.card_eq_zero
  rw [additiveArchHaar,hc,pow_zero,one_smul,Measure.map_map ratInfinity_continuous.measurable
    (additiveInfinityHomeomorph ℚ).symm.continuous.measurable]
  have he : ratInfinity ∘ (additiveInfinityHomeomorph ℚ).symm = ratMixed := by
    ext x
    exact congrArg ratMixed ((additiveInfinityHomeomorph ℚ).apply_symm_apply x)
  rw [he,ratMixed_preserving.map_eq]

theorem rat_adelicSqrtDiscr : adelicSqrtDiscr ℚ = 1 := by
  simp [adelicSqrtDiscr,Rat.numberField_discr]

end
end Matrices.Prescribed
