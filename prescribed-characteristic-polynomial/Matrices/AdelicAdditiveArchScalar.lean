module

public import Matrices.AdelicAdditiveArchBall
public import Matrices.AdelicAdditiveDet

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

def additiveArchUnit (z : (AdeleRing (𝓞 K) K)ˣ) : (mixedEmbedding.mixedSpace K)ˣ :=
  Units.map (((InfiniteAdeleRing.ringEquiv_mixedSpace K).toRingHom.comp
    (RingHom.fst _ (FiniteAdeleRing (𝓞 K) K))).toMonoidHom) z

def additiveStandardRegion (a : mixedEmbedding.mixedSpace K) : Set (AdeleRing (𝓞 K) K) :=
  {x | additiveInfinityHomeomorph K x.1 ∈ additiveArchBall a ∧
        x.2 ∈ Set.range (additiveIntegralMap (𝓞 K) K)}

theorem additiveStandard_volume (a : mixedEmbedding.mixedSpace K) :
    additiveAdeleHaar (𝓞 K) K (additiveStandardRegion a) = (adelicSqrtDiscr K)⁻¹ *
      (2 ^ InfinitePlace.nrComplexPlaces K * volume (additiveArchBall a)) :=
  additiveAdeleHaar_mixed (𝓞 K) K _ (additiveArchBall_open a).measurableSet

theorem additiveStandard_image (z : (AdeleRing (𝓞 K) K)ˣ)
    (hz : z.val.2 ∈ (additiveIntegralMap (𝓞 K) K).range)
    (hi : z.inv.2 ∈ (additiveIntegralMap (𝓞 K) K).range) :
    (fun x => z.val * x) '' additiveStandardRegion (K:=K) 1 =
      additiveStandardRegion (additiveArchUnit z).val := by
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace K
  let S := (additiveIntegralMap (𝓞 K) K).range
  have he (x : AdeleRing (𝓞 K) K) : z.val * x ∈ additiveStandardRegion (additiveArchUnit z).val ↔
      x ∈ additiveStandardRegion (K:=K) 1 := by
    change (e (z.val.1 * x.1) ∈ _ ∧ z.val.2 * x.2 ∈ S) ↔ (e x.1 ∈ _ ∧ x.2 ∈ S)
    rw [map_mul]
    refine and_congr (additiveArchBall_mul (additiveArchUnit z) (e x.1)) ⟨?_,S.mul_mem hz⟩
    intro h
    have hh := S.mul_mem hi h
    rw [← mul_assoc,show z.inv.2 * z.val.2 = 1 from congrArg Prod.snd z.inv_val,one_mul] at hh
    exact hh
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (he _).mpr hy
  · intro hx
    have hh : z.val * (z.inv * x) = x := by rw [← mul_assoc,z.val_inv,one_mul]
    exact ⟨z.inv*x,(he _).mp (hh.symm ▸ hx),hh⟩

theorem additiveScalar_arch (z : (AdeleRing (𝓞 K) K)ˣ)
    (hz : z.val.2 ∈ (additiveIntegralMap (𝓞 K) K).range)
    (hi : z.inv.2 ∈ (additiveIntegralMap (𝓞 K) K).range) :
    adelicScalarModule z = (additiveArchWeight (additiveArchUnit z).val).toReal := by
  let e : AdeleRing (𝓞 K) K ≃+ AdeleRing (𝓞 K) K := {
    toFun := fun x => z.val * x
    invFun := fun x => z.inv * x
    map_add' := mul_add z.val
    left_inv := fun x => by dsimp only;rw [← mul_assoc,z.inv_val,one_mul]
    right_inv := fun x => by dsimp only;rw [← mul_assoc,z.val_inv,one_mul] }
  have he := additive_image_scale _ (additiveAdeleHaar_cell (𝓞 K) K) e
    (continuous_const.mul continuous_id) (continuous_const.mul continuous_id)
      (additiveStandardRegion (K:=K) 1)
  have he' : ⇑e = fun x => z.val*x := rfl
  rw [he',additiveStandard_image z hz hi,additiveStandard_volume,additiveStandard_volume,
    additiveArchBall_volume (additiveArchUnit z).val] at he
  rw [adelicScalarModule_apply]
  apply congrArg ENNReal.toReal
  have hp := additiveArchBall_pos K
  have hf := additiveArchBall_finite K
  let C := (adelicSqrtDiscr K)⁻¹ * (2 ^ InfinitePlace.nrComplexPlaces K *
      volume (additiveArchBall (K:=K) 1))
  have hc : C ≠ 0 := mul_ne_zero (ENNReal.inv_ne_zero.mpr (adelicSqrtDiscr_ne_top K))
    (mul_ne_zero (by positivity) hp.ne')
  have ht : C ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (adelicSqrtDiscr_ne_zero K))
    (ENNReal.mul_ne_top (by finiteness) hf)
  have hc' : Function.Injective (fun y : ℝ≥0∞ => y*C) := by
    intro x y h
    simpa only [mul_assoc,ENNReal.mul_inv_cancel hc ht,mul_one] using congrArg (· * C⁻¹) h
  apply hc'
  dsimp only [C]
  rw [← he]
  ac_rfl

end
end Matrices
