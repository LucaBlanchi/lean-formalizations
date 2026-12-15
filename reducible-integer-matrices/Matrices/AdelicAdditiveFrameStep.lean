module

public import Matrices.AdelicAdditiveFrameAverage

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n a : ℕ}

theorem frameWeight_stab (I : Set ℝ) (a : ℕ) (s : AdelicGL K (n+1)) (hdet : s.val.det = 1)
    (u : AdelicVector K n) (Y : AdelicGL K n) :
    (adelicImageVolume Y)⁻¹ * frameWeight I (a+1) (s * additiveStabilizer u Y) =
      frameWeight I a Y := by
  have he : adelicAdditiveModule (s * additiveStabilizer u Y) = adelicAdditiveModule Y :=
    congrArg ENNReal.toReal (additiveStabilizer_module s hdet u Y)
  rw [frameWeight,he,additiveStabilizer_module s hdet,frameWeight]
  split
  · rw [pow_succ',←mul_assoc,ENNReal.inv_mul_cancel (adelicImageVolume_ne_zero Y)
      (adelicImageVolume_ne_top Y),one_mul]
  · rw [mul_zero]

theorem frameMajorant_fibre (b : Fin (n+1)) (x : AdelicVector K (n+1))
    (hx : centralizerCol (additiveSection 0 b x) = x)
    (hdet : (additiveSection 0 b x).val.det = 1)
    (I : Set ℝ) {f : AdelicFrame K (n+1) (a+1) → ℝ≥0∞} (hf : Measurable f) :
    additiveFibre (canonicalAdelicHaar K n) (frameMajorant b I f) (additiveSection 0 b x) =
      frameAverage I (frameFibre (additiveSection 0 b x) f) := by
  rw [frameAverage,← lintegral_indicator (centralizerCell_measurable K n)]
  unfold additiveFibre
  apply lintegral_congr
  intro Y
  rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (adelicImageVolume_ne_zero Y))]
  by_cases hy : Y ∈ centralizerCell K n
  · rw [Set.indicator_of_mem hy,←frame_torus _ _ hf,←lintegral_indicator (adelicVectorCell_measurable K n),
      ← lintegral_const_mul' _ _ (show frameWeight I a Y ≠ ∞ by
        unfold frameWeight;split;exact ENNReal.pow_ne_top (adelicImageVolume_ne_top _);simp)]
    apply lintegral_congr
    intro u
    rw [frameMajorant,← mul_assoc,frameWeight_stab _ _ _ hdet]
    unfold frameExtended
    by_cases hu : u ∈ adelicVectorCell K n
    · rw [Set.indicator_of_mem ((frameRegion_stab b x hx u Y).mpr ⟨hy,hu⟩),
        Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem (mt (frameRegion_stab b x hx u Y).mp (fun h => hu h.2)),
        Set.indicator_of_notMem hu]
  · rw [Set.indicator_of_notMem hy]
    have hh (u : AdelicVector K n) : frameExtended b (additiveSection 0 b x * additiveStabilizer u Y) f = 0 :=
      Set.indicator_of_notMem (mt (frameRegion_stab b x hx u Y).mp (fun h => hy h.1)) _
    simp only [frameMajorant,hh,mul_zero,lintegral_zero]

end
end Matrices
