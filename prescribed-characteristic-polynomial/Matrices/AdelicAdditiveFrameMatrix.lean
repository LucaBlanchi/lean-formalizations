module

public import Matrices.AdelicAdditiveFrameRight
public import Mathlib.Analysis.Matrix.MeasurableSpace

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n a : ℕ}

abbrev RectAdelic (K : Type*) [Field K] [NumberField K] (n a : ℕ) :=
  Matrix (Fin n) (Fin a) (AdeleRing (𝓞 K) K)

def rectHaar (K : Type*) [Field K] [NumberField K] (n a : ℕ) :
    Measure (RectAdelic K n a) := frameHaar K a n

def frameRect (Z : AdelicFrame K n a) : RectAdelic K n a :=
  Matrix.of (fun i j => Z j i)

theorem frameRect_preserving (K : Type*) [Field K] [NumberField K] (n a : ℕ) :
    MeasurePreserving frameRect (frameHaar K n a) (rectHaar K n a) :=
  additive_transpose (Fin a) (Fin n) (additiveAdeleHaar (𝓞 K) K)

theorem frameRect_eval (g : AdelicGL K n) (h : AdelicGL K a) (Z : Matrix (Fin n) (Fin a) K) :
    frameRect (frameRight h (frameEval g Z)) =
      g.val * Z.map (algebraMap K (AdeleRing (𝓞 K) K)) * h.inv := by
  ext i j : 1
  change (∑ k, h.inv k j * (∑ l, g.val i l * algebraMap K (AdeleRing (𝓞 K) K) (Z l k))) =
    ∑ k, (∑ l, g.val i l * algebraMap K (AdeleRing (𝓞 K) K) (Z l k)) * h.inv k j
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def frameTest (h : AdelicGL K a) (f : RectAdelic K n a → ℝ≥0∞) (Z : AdelicFrame K n a) :=
  (adelicImageVolume h)⁻¹ ^ n * f (frameRect (frameRight h Z))

theorem frameTest_measurable (h : AdelicGL K a) {f : RectAdelic K n a → ℝ≥0∞} (hf : Measurable f) :
    Measurable (frameTest h f) := measurable_const.mul
      ((hf.comp (frameRect_preserving K n a).measurable).comp (frameRight_preserving h n).measurable)

theorem frameTest_lintegral (h : AdelicGL K a)
    {f : RectAdelic K n a → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ Z, frameTest h f Z ∂frameHaar K n a) = ∫⁻ X, f X ∂rectHaar K n a := by
  have he := frameRect_preserving K n a
  have H := frameRight_preserving h n
  let F (Z : AdelicFrame K n a) := f (frameRect Z)
  have hF : Measurable F := hf.comp he.measurable
  change (∫⁻ Z, _ * F (frameRight h Z) ∂_) = _
  erw [lintegral_const_mul _ (hF.comp H.measurable),H.lintegral_comp hF,
    lintegral_smul_measure,smul_eq_mul,← mul_assoc,← mul_pow,
    ENNReal.inv_mul_cancel (adelicImageVolume_ne_zero h) (adelicImageVolume_ne_top h),one_pow,one_mul]
  exact he.lintegral_comp hf

end
end Matrices
