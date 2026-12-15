module

public import Matrices.AdelicAdditiveRectangular
public import Matrices.CentralizerWOne

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix Filter
open scoped Classical ENNReal
noncomputable section

universe u

def rectangularCost (k n a : ℕ) (A B T : ℝ) :=
  (ENNReal.ofReal (Real.exp (-2*(k:ℝ)*(∑' q : ℕ, 1/(q:ℝ)^2))))⁻¹ ^ a *
    ENNReal.ofReal ((2*B+1)/Real.log 2 * Real.log T) *
      (centralizerConstant k (n-a-1) * 2^(3*k+1) * ENNReal.ofReal ((2*A*Real.log T)^(6*k)))

theorem rectangularCost_ne_top (k n a : ℕ) (A B T : ℝ) : rectangularCost k n a A B T ≠ ∞ := by
  apply ENNReal.mul_ne_top
  · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')) ENNReal.ofReal_ne_top
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (centralizerConstant_ne_top _ _) (by finiteness))
      ENNReal.ofReal_ne_top

theorem rectangular_band_eventually {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    ∀ᶠ T : ℝ in atTop, ∀ (K : Type u) [Field K] [NumberField K]
      {n a : ℕ}, a < n → 2^(Module.finrank ℚ K+1)*adelicSqrtDiscr K ≤ ENNReal.ofReal (T^A) →
      CentralizerFiniteBound (centralizerPlaces K (T^A)) →
      ∀ (h : AdelicGL K a) (f : RectAdelic K n a → ℝ≥0∞), Measurable f →
      (∫⁻ g in centralizerCell K n ∩ {g | adelicAdditiveModule g ∈ Set.Icc (T^(-B)) (T^B)},
        rectangularSum g h f ∂canonicalAdelicHaar K n) ≤
        rectangularCost (Module.finrank ℚ K) n a A B T * adelicSqrtDiscr K ^ (n^2) *
          ∫⁻ X, f X ∂rectHaar K n a := by
  filter_upwards [centralizer_band_eventually.{u} hA hB] with T ht
  intro K _ _ n a ha hd hs h f hf
  have H := ht K (n-a-1) hd hs
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n-a)] at H
  apply (rectangular_average measurableSet_Icc ha h hf).trans
  apply mul_le_mul_left
  apply (mul_le_mul_right H _).trans
  unfold rectangularCost primitiveLowerConstant
  rw [NumberField.RingOfIntegers.rank]
  have he : n^2 = (n^2-(n-a)^2)+(n-a)^2 := (Nat.sub_add_cancel (Nat.pow_le_pow_left (by omega) _)).symm
  conv_rhs => rhs; rw [he,pow_add]
  exact le_of_eq (by ac_rfl)

end
end Matrices
