module

public import Matrices.AdelicAdditiveChain
public import Matrices.AdelicAdditiveCost
public import Matrices.AdelicAdditiveRectangularRank
public import Matrices.CentralizerSquareBound

@[expose] public section

namespace Matrices
open NumberField MeasureTheory Filter Matrix
open scoped ENNReal
noncomputable section
universe u

def chainBand (K : Type*) [Field K] [NumberField K] (m : ℕ) (B T : ℝ) :=
  centralizerCell K m ∩ {g | adelicAdditiveModule g ∈ Set.Icc (T^(-B)) (T^B)}

theorem chainBand_measurable (K : Type*) [Field K] [NumberField K] (m : ℕ) (B T : ℝ) :
    MeasurableSet (chainBand K m B T) :=
  (centralizerCell_measurable K m).inter
    (measurableSet_Icc.preimage adelicAdditiveModule_measurable)

theorem chain_terminal {L B : ℝ} (hL : 0 < L) (hB : 0 ≤ B) :
    ∀ᶠ T : ℝ in atTop, ∀ (K : Type u) [Field K] [NumberField K]
      {m n : ℕ}, 0 < m → m ≤ n → Module.finrank ℚ K ≤ n →
      2^(Module.finrank ℚ K+1)*adelicSqrtDiscr K ≤ ENNReal.ofReal (T^L) →
      canonicalAdelicHaar K m (chainBand K m B T) ≤
        chainFactor n L B T * adelicSqrtDiscr K ^ (m^2) := by
  filter_upwards [centralizer_band_uniform.{u} hL hB, eventually_ge_atTop (Real.exp 1)] with T ht hT
  intro K _ _ m n hp hm hk hd
  cases m with
  | zero => omega
  | succ m =>
    apply le_trans (ht K m hd)
    apply le_trans _ (mul_le_mul_left (rectangularCost_le_factor hk hm (Nat.zero_le n) L B hT) _)
    simp only [rectangularCost, pow_zero,one_mul,Nat.sub_zero,Nat.add_sub_cancel]
    exact le_of_eq (by ring)

theorem chain_unequal {L B : ℝ} (hL : 0 < L) (hB : 0 ≤ B) :
    ∀ᶠ T : ℝ in atTop, ∀ (K : Type u) [Field K] [NumberField K]
      {a m n : ℕ}, a < m → m ≤ n → Module.finrank ℚ K ≤ n →
      2^(Module.finrank ℚ K+1)*adelicSqrtDiscr K ≤ ENNReal.ofReal (T^L) →
      ∀ (h : AdelicGL K a) (f : RectAdelic K m a → ℝ≥0∞), Measurable f →
      (∫⁻ X, f X ∂rectHaar K m a) ≤ 1 →
      (∫⁻ g in chainBand K m B T, rectangularSum g h f ∂canonicalAdelicHaar K m) ≤
        chainFactor n L B T * adelicSqrtDiscr K ^ (m^2) := by
  filter_upwards [rectangular_band_uniform.{u} hL hB, eventually_ge_atTop (Real.exp 1)] with T ht hT
  intro K _ _ a m n ha hm hk hd h f hf hi
  apply (ht K ha hd h f hf).trans
  apply (mul_le_mul_right hi _).trans
  rw [mul_one]
  exact mul_le_mul_left (rectangularCost_le_factor hk hm (ha.le.trans hm) L B hT) _

theorem chain_equal {L : ℝ} (hL : 0 < L) :
    ∀ᶠ T : ℝ in atTop, ∀ (K : Type u) [Field K] [NumberField K]
      {m n : ℕ}, m ≤ n → Module.finrank ℚ K ≤ n →
      ∀ (A B C : ℝ), max C (C*(m*Module.finrank ℚ K:ℕ)+A+2*B) ≤ L →
      ∀ h ∈ chainBand K m B T,
      ∀ (φ : AdelicGL K m → ℝ≥0∞)
        (f : CentralizerFullGrid K m (centralizerPlaces K (T^L)) → ℝ≥0∞),
      Measurable φ → Measurable f →
      (∀ g, φ g ≠ 0 → CentralizerSupport g T A C) →
      (∀ g ∈ centralizerTail K m (T^L), φ g ≤ f (centralizerEntries _ g)) →
      (∫⁻ z, f z ∂centralizerFullGridHaar K m (centralizerPlaces K (T^L))) ≤
        adelicSqrtDiscr K ^ (m^2) →
    ∫⁻ g in chainBand K m B T,
       ENNReal.ofReal (adelicAdditiveModule g / adelicAdditiveModule h)^m *
         (∑' z : GL (Fin m) K, φ (g * principalGLMap (𝓞 K) K m z * h⁻¹)) ∂canonicalAdelicHaar K m ≤
      chainFactor n L B T * adelicSqrtDiscr K ^ (m^2) := by
  filter_upwards [centralizer_square_eventually.{u} hL, eventually_ge_atTop (Real.exp 1)] with T ht hT
  intro K _ _ m n hm hk A B C hL' h hh φ f hφ hf hs hd hi
  apply (ht K m h A B C hL' hh.2.2 φ f hφ hf hs hd hi).trans
  rw [mul_comm]
  exact mul_le_mul_left (squareCost_le_chain hk hm hL B hT) _

instance canonicalAdelicHaar_sigmaFinite (K : Type*) [Field K] [NumberField K] (m : ℕ) :
    SigmaFinite (canonicalAdelicHaar K m) := by
  unfold canonicalAdelicHaar productAdelicHaar
  exact (adelicGLProduct K m).symm.toHomeomorph.measurableEmbedding.sigmaFinite_map

theorem chain_average {r n : ℕ} (K : Fin (r+1) → Type u) [∀ i, Field (K i)]
    [∀ i, NumberField (K i)] (m : Fin (r+1) → ℕ) (L B T : ℝ)
    (F : ∀ i : Fin r, AdelicGL (K i.castSucc) (m i.castSucc) → AdelicGL (K i.succ) (m i.succ) → ℝ≥0∞)
    (hf : ∀ i, Measurable (Function.uncurry (F i)))
    (hb : ∀ i : Fin r, ∀ h ∈ chainBand (K i.succ) (m i.succ) B T,
      (∫⁻ g in chainBand (K i.castSucc) (m i.castSucc) B T, F i g h
        ∂canonicalAdelicHaar (K i.castSucc) (m i.castSucc)) ≤
        chainFactor n L B T * adelicSqrtDiscr (K i.castSucc) ^ (m i.castSucc ^ 2))
    (hl : canonicalAdelicHaar (K (Fin.last r)) (m (Fin.last r))
        (chainBand (K (Fin.last r)) (m (Fin.last r)) B T) ≤
        chainFactor n L B T * adelicSqrtDiscr (K (Fin.last r)) ^ (m (Fin.last r) ^ 2)) :
    ∫⁻ x in Set.univ.pi (fun i => chainBand (K i) (m i) B T),
        ∏ i : Fin r, F i (x i.castSucc) (x i.succ)
        ∂Measure.pi (fun i => canonicalAdelicHaar (K i) (m i)) ≤
      chainFactor n L B T ^ (r+1) * ∏ i, adelicSqrtDiscr (K i) ^ (m i ^ 2) := by
  apply le_trans (setLIntegral_adjacent_prod (fun i => canonicalAdelicHaar (K i) (m i))
    (fun i => chainBand (K i) (m i) B T) (fun i => chainBand_measurable _ _ _ _)
    F (fun i => chainFactor n L B T * adelicSqrtDiscr (K i) ^ (m i ^ 2)) hf hb hl)
  rw [Finset.prod_mul_distrib,Finset.prod_const, Finset.card_univ,Fintype.card_fin]

end
end Matrices
