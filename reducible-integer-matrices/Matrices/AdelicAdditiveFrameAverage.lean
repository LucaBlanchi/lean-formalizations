module

public import Matrices.AdelicAdditiveFrameTorus
public import Matrices.AdelicAdditiveColumnRatio

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n a : ℕ}

def frameWeight (I : Set ℝ) (a : ℕ) (g : AdelicGL K n) : ℝ≥0∞ :=
  if adelicAdditiveModule g ∈ I then adelicImageVolume g ^ a else 0

def frameAverage (I : Set ℝ) (f : AdelicFrame K n a → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ g in centralizerCell K n, frameWeight I a g * frameSum g f ∂canonicalAdelicHaar K n

def frameMajorant (b : Fin (n+1)) (I : Set ℝ)
    (f : AdelicFrame K (n+1) (a+1) → ℝ≥0∞) (g : AdelicGL K (n+1)) :=
  frameWeight I (a+1) g * frameExtended b g f

theorem frameWeight_measurable (K : Type*) [Field K] [NumberField K] (n a : ℕ)
    {I : Set ℝ} (hI : MeasurableSet I) : Measurable (frameWeight (K:=K) (n:=n) I a) :=
  Measurable.ite (adelicAdditiveModule_measurable hI)
    (adelicImageVolume_measurable.pow_const a) measurable_const

theorem frameWeight_right (I : Set ℝ) (a : ℕ) (g : AdelicGL K n) (A : GL (Fin n) K) :
    frameWeight I a (g * principalGLMap (𝓞 K) K n A) = frameWeight I a g := by
  have he : adelicImageVolume (principalGLMap (𝓞 K) K n A) = 1 :=
    adelicImageVolume_of_diagonal _ ⟨A,rfl⟩
  have ht : adelicAdditiveModule (principalGLMap (𝓞 K) K n A) = 1 :=
    adelicAdditiveModule_principal ⟨_,A,rfl⟩
  rw [frameWeight,frameWeight,map_mul,ht,adelicImageVolume_mul,he,mul_one,mul_one]

theorem frameMajorant_measurable (b : Fin (n+1))
    {I : Set ℝ} (hI : MeasurableSet I) {f : AdelicFrame K (n+1) (a+1) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (frameMajorant b I f) :=
  (frameWeight_measurable K _ _ hI).mul (frameExtended_measurable b hf)

theorem frameAverage_unfold (b : Fin (n+1)) (hb : 0 ≠ b)
    {I : Set ℝ} (hI : MeasurableSet I) {f : AdelicFrame K (n+1) (a+1) → ℝ≥0∞} (hf : Measurable f) :
    frameAverage I f ≤ ∫⁻ g, frameMajorant b I f g ∂canonicalAdelicHaar K (n+1) := by
  rw [← centralizer_unfold _ (frameMajorant_measurable b hI hf)]
  apply lintegral_mono
  intro g
  simp only [frameMajorant,frameWeight_right,ENNReal.tsum_mul_left]
  exact mul_le_mul_right (frameSum_le b hb g f) _

end
end Matrices
