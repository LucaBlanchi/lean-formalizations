module

public import Matrices.AdelicAdditiveFrameMatrix
public import Matrices.AdelicAdditiveFrameBound

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n a : ℕ}

def rectangularSum (g : AdelicGL K n) (h : AdelicGL K a) (f : RectAdelic K n a → ℝ≥0∞) :=
  adelicImageVolume g ^ a * (adelicImageVolume h)⁻¹ ^ n *
    ∑' M : RationalFrame K n a, f (g.val * M.val.map (algebraMap K (AdeleRing (𝓞 K) K)) * h.inv)

theorem rectangular_average_eq {I : Set ℝ} (hI : MeasurableSet I) (h : AdelicGL K a)
    (f : RectAdelic K n a → ℝ≥0∞) :
    (∫⁻ g in centralizerCell K n ∩ {g | adelicAdditiveModule g ∈ I},
      rectangularSum g h f ∂canonicalAdelicHaar K n) = frameAverage I (frameTest h f) := by
  let S := {g : AdelicGL K n | adelicAdditiveModule g ∈ I}
  have hs : MeasurableSet S := adelicAdditiveModule_measurable hI
  rw [Set.inter_comm,← Measure.restrict_restrict hs,← lintegral_indicator hs]
  apply lintegral_congr
  intro g
  by_cases hg : g ∈ S
  · rw [Set.indicator_of_mem hg]
    unfold rectangularSum frameWeight frameSum frameTest
    rw [ite_eq_left (show adelicAdditiveModule g ∈ I from hg),ENNReal.tsum_mul_left,mul_assoc]
    simp_rw [frameRect_eval]
  · rw [Set.indicator_of_notMem hg,frameWeight,ite_eq_right (show adelicAdditiveModule g ∉ I from hg),
      zero_mul]

theorem rectangular_average {I : Set ℝ} (hI : MeasurableSet I) (ha : a < n)
    (h : AdelicGL K a) {f : RectAdelic K n a → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ g in centralizerCell K n ∩ {g | adelicAdditiveModule g ∈ I},
      rectangularSum g h f ∂canonicalAdelicHaar K n) ≤
      adelicSqrtDiscr K ^ (n^2-(n-a)^2) * (ENNReal.ofReal (primitiveLowerConstant K))⁻¹ ^ a *
        frameVolume K (n-a) I * ∫⁻ X, f X ∂rectHaar K n a := by
  have H := frame_bound K (n-a) a (by omega) hI
  rw [Nat.sub_add_cancel ha.le] at H
  rw [rectangular_average_eq hI,←frameTest_lintegral h hf]
  exact H _ (frameTest_measurable h hf)

end
end Matrices
