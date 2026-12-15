module

public import Matrices.AdelicAdditiveArchWeighted

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

def additiveTest (f : (Fin n → Fin n → InfiniteAdeleRing K) → ℝ≥0∞)
    (g : AdelicGL K n) : ℝ≥0∞ :=
  if (adelicGLProduct K n g).2 ∈ IntegralFiniteGL K n then
    adelicImageVolume g ^ n * f (fun i j => (adelicGLProduct K n g).1.val i j) else 0

theorem additiveTest_measurable {f : (Fin n → Fin n → InfiniteAdeleRing K) → ℝ≥0∞}
    (hf : Measurable f) : Measurable (additiveTest f) := by
  apply Measurable.ite _ _ measurable_const
  · exact (adelicGLProduct K n).continuous.snd.measurable
      (integralFiniteGL_compact_open K n).2.measurableSet
  · apply (adelicImageVolume_measurable.pow_const n).mul
    exact hf.comp (show Continuous (fun g i j => (adelicGLProduct K n g).1.val i j) by
      exact continuous_pi fun i => continuous_pi fun j =>
        ((Units.continuous_val.comp (adelicGLProduct K n).continuous.fst).matrix_elem i j)).measurable

theorem additiveTest_lintegral {f : (Fin n → Fin n → InfiniteAdeleRing K) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ g, additiveTest f g ∂canonicalAdelicHaar K n) =
      ∫⁻ X, f X ∂additiveGrid (Fin n) (Fin n) (additiveArchHaar K) := by
  rw [canonicalAdelicHaar,productAdelicHaar_lintegral _ _ _ (additiveTest_measurable hf),
    ← additiveArch_weighted hf]
  apply lintegral_congr
  intro a
  let c := additiveArchDet a ^ n * f (fun i j => a.val i j)
  let S := (IntegralFiniteGL K n : Set (FiniteAdelicGL K n))
  have hm : MeasurableSet S := (integralFiniteGL_compact_open K n).2.measurableSet
  have he : ∀ b, additiveTest f ((adelicGLProduct K n).symm (a,b)) =
      S.indicator (fun _ => c) b := by
    intro b
    by_cases h : b ∈ S
    · have hp : (adelicGLProduct K n ((adelicGLProduct K n).symm (a,b))).2 ∈ IntegralFiniteGL K n := by
        rwa [(adelicGLProduct K n).apply_symm_apply]
      rw [additiveTest,ite_eq_left hp,additiveArch_det _ hp,(adelicGLProduct K n).apply_symm_apply,
        Set.indicator_of_mem h]
    · simp [additiveTest,S,Set.indicator,show b ∉ IntegralFiniteGL K n from h]
  simp_rw [he]
  rw [lintegral_indicator hm,setLIntegral_const,show finiteAdelicHaar K n S = 1 from
    finiteAdelicHaar_integral K n,mul_one]

end
end Matrices
