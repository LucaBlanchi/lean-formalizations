module

public import Matrices.AdelicAdditiveRectangularBand
public import Matrices.CentralizerFiniteBound

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix Filter
open scoped Classical ENNReal
noncomputable section

universe u

theorem centralizer_unit_uniform :
    ∀ᶠ X : ℝ in atTop, ∀ (K : Type u) [Field K] [NumberField K]
      (n : ℕ), 2^(Module.finrank ℚ K+1)*adelicSqrtDiscr K ≤ ENNReal.ofReal X →
      centralizerW K (n+1) ≤ centralizerConstant (Module.finrank ℚ K) n *
        2^(3*Module.finrank ℚ K+1) * ENNReal.ofReal ((2*Real.log X)^(6*Module.finrank ℚ K)) *
          adelicSqrtDiscr K ^ ((n+1)^2) := by
  filter_upwards [centralizer_unit_eventually.{u}] with T ht
  intro K _ _ n hd
  exact ht K n hd (centralizer_finite_bound K _)

theorem centralizer_band_uniform {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    ∀ᶠ T : ℝ in atTop, ∀ (K : Type u) [Field K] [NumberField K]
      (n : ℕ), 2^(Module.finrank ℚ K+1)*adelicSqrtDiscr K ≤ ENNReal.ofReal (T^A) →
      canonicalAdelicHaar K (n+1) (centralizerCell K (n+1) ∩
        {g | adelicAdditiveModule g ∈ Set.Icc (T^(-B)) (T^B)}) ≤
      ENNReal.ofReal ((2*B+1)/Real.log 2 * Real.log T) *
        (centralizerConstant (Module.finrank ℚ K) n * 2^(3*Module.finrank ℚ K+1) *
          ENNReal.ofReal ((2*A*Real.log T)^(6*Module.finrank ℚ K)) *
          adelicSqrtDiscr K ^ ((n+1)^2)) := by
  filter_upwards [centralizer_band_eventually.{u} hA hB] with T ht
  intro K _ _ n hd
  exact ht K n hd (centralizer_finite_bound K _)

theorem rectangular_band_uniform {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    ∀ᶠ T : ℝ in atTop, ∀ (K : Type u) [Field K] [NumberField K]
      {n a : ℕ}, a < n → 2^(Module.finrank ℚ K+1)*adelicSqrtDiscr K ≤ ENNReal.ofReal (T^A) →
      ∀ (h : AdelicGL K a) (f : RectAdelic K n a → ℝ≥0∞), Measurable f →
      (∫⁻ g in centralizerCell K n ∩ {g | adelicAdditiveModule g ∈ Set.Icc (T^(-B)) (T^B)},
        rectangularSum g h f ∂canonicalAdelicHaar K n) ≤
        rectangularCost (Module.finrank ℚ K) n a A B T * adelicSqrtDiscr K ^ (n^2) *
          ∫⁻ X, f X ∂rectHaar K n a := by
  filter_upwards [rectangular_band_eventually.{u} hA hB] with T ht
  intro K _ _ n a ha hd
  exact ht K ha hd (centralizer_finite_bound K _)

end
end Matrices
