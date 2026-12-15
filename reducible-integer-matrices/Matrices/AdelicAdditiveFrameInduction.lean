module

public import Matrices.AdelicAdditiveFrameStep
public import Matrices.AdelicAdditiveFrameFibre

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n a : ℕ}

def FrameBound (K : Type*) [Field K] [NumberField K] (n a : ℕ) (I : Set ℝ) (C : ℝ≥0∞) : Prop :=
  ∀ f : AdelicFrame K n a → ℝ≥0∞, Measurable f →
    frameAverage I f ≤ C * ∫⁻ Z, f Z ∂frameHaar K n a

theorem frame_column_step (b : Fin (n+1)) (hb : 0 ≠ b) {I : Set ℝ} (hI : MeasurableSet I)
    {C : ℝ≥0∞} (ih : FrameBound K n a I C) {f : AdelicFrame K (n+1) (a+1) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ g, frameMajorant b I f g ∂adelicColumnMeasure b (canonicalAdelicHaar K n)) ≤
      C * ∫⁻ Z, f Z ∂frameHaar K (n+1) (a+1) := by
  rw [adelicColumnMeasure_lintegral _ _ (frameMajorant_measurable b hI hf),
    ← frameFirst_integral hf]
  have hm : Measurable (fun x => ∫⁻ W, f (Fin.cons x W) ∂frameHaar K (n+1) a) :=
    Measurable.lintegral_prod_right (hf.comp (frameCons_measurable K (n+1) a))
  rw [← lintegral_const_mul C hm]
  apply lintegral_mono_ae
  filter_upwards [additiveSection_ae K hb] with x hx
  have he : centralizerCol (additiveSection 0 b x) = x := funext hx.2
  rw [frameMajorant_fibre b x he hx.1 I hf]
  exact (ih _ (frameFibre_measurable _ hf)).trans_eq (by rw [frameFibre_integral _ hx.1 hf,he])

end
end Matrices
