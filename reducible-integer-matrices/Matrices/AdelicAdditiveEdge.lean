module

public import Matrices.AdelicAdditiveRows
public import Matrices.AdelicAdditiveSquareFrame

@[expose] public section

namespace Matrices
open NumberField MeasureTheory Filter Matrix
open scoped ENNReal
noncomputable section
universe u

/-- Adjacent columns of different primary factors do not interact. Within one factor
the full-rank sum is rectangular, with extra cutoff conditions in the square case. -/
inductive ChainEdge (L B T : ℝ) (K : Type u) [Field K] [NumberField K] (m : ℕ) :
    ∀ {Y : Type u} [MeasurableSpace Y], Set Y → (AdelicGL K m → Y → ℝ≥0∞) → Prop
  | boundary {Y : Type u} [MeasurableSpace Y] (S : Set Y) :
      ChainEdge L B T K m S (fun _ _ => 1)
  | unequal {a : ℕ} (ha : a < m) (f : RectAdelic K m a → ℝ≥0∞)
      (hf : Measurable f) (hi : (∫⁻ X, f X ∂rectHaar K m a) ≤ 1) :
      ChainEdge L B T K m (chainBand K a B T) (fun g h => rectangularSum g h f)
  | equal {A C : ℝ} (hL : max C (C*(m*Module.finrank ℚ K:ℕ)+A+2*B) ≤ L)
      (φ : RectAdelic K m m → ℝ≥0∞) (hf : Measurable φ)
      (f : CentralizerFullGrid K m (centralizerPlaces K (T^L)) → ℝ≥0∞) (hfm : Measurable f)
      (hs : ∀ g : AdelicGL K m, φ g.val ≠ 0 → CentralizerSupport g T A C)
      (hd : ∀ g ∈ centralizerTail K m (T^L), φ g.val ≤ f (centralizerEntries _ g))
      (hi : (∫⁻ z, f z ∂centralizerFullGridHaar K m (centralizerPlaces K (T^L))) ≤
        adelicSqrtDiscr K ^ (m^2)) :
      ChainEdge L B T K m (chainBand K m B T) (fun g h => rectangularSum g h φ)

theorem ChainEdge.measurable {L B T : ℝ} {K : Type u} [Field K] [NumberField K]
    {m : ℕ} {Y : Type u} [MeasurableSpace Y] {S : Set Y} {F : AdelicGL K m → Y → ℝ≥0∞}
    (h : ChainEdge L B T K m S F) : Measurable (Function.uncurry F) := by
  cases h with
  | boundary => exact measurable_const
  | unequal _ _ hf _ => exact rectangularSum_measurable hf
  | equal _ _ hf _ _ _ _ _ => exact rectangularSum_measurable hf

theorem chain_edge_bound {L B : ℝ} (hL : 0 < L) (hB : 0 ≤ B) :
    ∀ᶠ T : ℝ in atTop, ∀ (K : Type u) [Field K] [NumberField K]
      {m n : ℕ}, 0 < m → m ≤ n → Module.finrank ℚ K ≤ n →
      2^(Module.finrank ℚ K+1)*adelicSqrtDiscr K ≤ ENNReal.ofReal (T^L) →
      ∀ {Y : Type u} [MeasurableSpace Y] {S : Set Y} {F : AdelicGL K m → Y → ℝ≥0∞},
      ChainEdge L B T K m S F → ∀ y ∈ S,
      (∫⁻ g in chainBand K m B T, F g y ∂canonicalAdelicHaar K m) ≤
        chainFactor n L B T * adelicSqrtDiscr K ^ (m^2) := by
  filter_upwards [chain_terminal.{u} hL hB, chain_unequal.{u} hL hB, chain_equal.{u} hL]
    with T ht hu he
  intro K _ _ m n hp hm hk hd Y _ S F h
  cases h with
  | boundary =>
    intro y _
    rw [setLIntegral_const,one_mul]
    exact ht K hp hm hk hd
  | unequal ha f hf hi =>
    intro y _
    exact hu K ha hm hk hd y f hf hi
  | equal hL' φ hf f hfm hs hdom hi =>
    intro y hy
    simp_rw [rectangularSum_square]
    exact he K hm hk _ B _ hL' y hy (fun g => φ g.val) f
      (hf.comp Units.continuous_val.measurable) hfm hs hdom hi

theorem chain_average_uniform {L B : ℝ} (hL : 0 < L) (hB : 0 ≤ B) :
    ∀ᶠ T : ℝ in atTop, ∀ {r n : ℕ} (K : Fin (r+1) → Type u)
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] (m : Fin (r+1) → ℕ),
    (∀ i, 0 < m i) → (∀ i, m i ≤ n) → (∀ i, Module.finrank ℚ (K i) ≤ n) →
    (∀ i, 2^(Module.finrank ℚ (K i)+1)*adelicSqrtDiscr (K i) ≤ ENNReal.ofReal (T^L)) →
    ∀ F : ∀ i : Fin r, AdelicGL (K i.castSucc) (m i.castSucc) → AdelicGL (K i.succ) (m i.succ) → ℝ≥0∞,
    (∀ i : Fin r, ChainEdge L B T (K i.castSucc) (m i.castSucc)
      (chainBand (K i.succ) (m i.succ) B T) (F i)) →
    ∫⁻ x in Set.univ.pi (fun i => chainBand (K i) (m i) B T),
        ∏ i : Fin r, F i (x i.castSucc) (x i.succ)
        ∂Measure.pi (fun i => canonicalAdelicHaar (K i) (m i)) ≤
      chainFactor n L B T ^ (r+1) * ∏ i, adelicSqrtDiscr (K i) ^ (m i ^ 2) := by
  filter_upwards [chain_terminal.{u} hL hB, chain_edge_bound.{u} hL hB] with T ht he
  intro r n K _ _ m hp hm hk hd F hf
  exact chain_average K m L B T F (fun i => (hf i).measurable)
    (fun i => he _ (hp _) (hm _) (hk _) (hd _) (hf i))
    (ht _ (hp _) (hm _) (hk _) (hd _))

end
end Matrices
