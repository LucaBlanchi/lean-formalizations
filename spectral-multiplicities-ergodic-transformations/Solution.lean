module

public import Proofs

@[expose] public noncomputable section

namespace SpectralMultiplicity
open Classical Module MeasureTheory Measure Function Finset Filter
open scoped RealInnerProductSpace

/-- §2. A single torsion group realizes all orbit counts, with nested subgroups. -/
theorem universal_orbits (m : ℕ) (hm : 0 < m) :
    ∃ (B : Type) (_ : AddCommGroup B) (v : B ≃+ B) (D : Set ℕ → AddSubgroup B),
      Countable B ∧ (∀ b : B, ∃ n : ℕ, 0 < n ∧ n • b = 0) ∧
      (∀ b, 0 < Function.minimalPeriod v b) ∧ Monotone D ∧
      ∀ E : Set ℕ, m ∈ E → 0 ∉ E →
        (∀ b ∈ D E, b ≠ 0 → m ∣ Function.minimalPeriod v b) ∧
        E = retained m v (D E) '' (D E : Set B) := by
  exact orbit_proof m hm

/-- §5.1. The generic upper bound forces the exact fibre and retained ranks. -/
theorem fibre_rank {m r : ℕ} [NeZero m] [NeZero r]
    {H : Type} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    (F : Fibre m r H) [Nontrivial H] (hu : finrank ℂ H ≤ m.lcm r) :
    finrank ℂ H = m.lcm r ∧ ∀ s : Finset (ZMod r),
      finrank ℂ (LinearMap.range (F.projection s)) = m.lcm r / r * s.card := by
  exact F.rank_formula hu

/-- §§2, 5.1. All positive integer sets containing m occur as retained fibre ranks. -/
theorem rank_realization (m : ℕ) [NeZero m] :
    ∃ (B : Type) (_ : AddCommGroup B) (v : B ≃+ B) (D : Set ℕ → AddSubgroup B),
      Countable B ∧ (∀ b : B, ∃ n : ℕ, 0 < n ∧ n • b = 0) ∧
      (∀ b, 0 < Function.minimalPeriod v b) ∧ Monotone D ∧
      ∀ E : Set ℕ, m ∈ E → 0 ∉ E → E = {k | occurs m v (D E) k} := by
  exact realization_proof m

/-- §3.2. Simultaneous averaging, conditional norms and all centered correlations. -/
theorem simultaneous_averaging {H I Ω : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype I] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : I → Ω → H) (hi : ∀ i, Integrable (f i) μ)
    (hz : ∀ i, ∫ ω, f i ω ∂μ = 0) (hn : ∀ i ω, ‖f i ω‖ ≤ 1)
    (y : I → H) {η : ℝ} (hy : ∀ i, ‖y i‖ ≤ η) (ho : ∀ i ω, ⟪y i, f i ω⟫ = 0)
    {k : ℕ} (hk : 0 < k) :
    ∃ a : Fin k → Ω, (∑ i, ‖average (f i) a‖^2) ≤ (Fintype.card I : ℝ) / k ∧
      (∀ i, ‖y i + average (f i) a‖^2 ≤ η^2 + (Fintype.card I : ℝ) / k) ∧
      ∀ i j (T : H →ₗᵢ[ℝ] H),
        |⟪T (y i + average (f i) a), y j + average (f j) a⟫| ≤
          η^2 + (Fintype.card I : ℝ) / k := by
  exact sampling_proof f hi hz hn y hy ho hk

/-- §3.2. The separated-time estimate for the Bernoulli branch. -/
theorem separated_times {k : ℕ} (hk : 0 < k) (C : ℤ → ℝ) (z η : ℝ) (hη : 0 ≤ η)
    (hb : ∀ n, |C n - z| ≤ 1) {M l : ℤ} (hl : 2*M < l)
    (hm : ∀ n, M < |n| → |C n - z| ≤ η) (n : ℤ) :
    |grid (k := k) (fun i j => C (n + l * ((i.val : ℤ)-j.val))) - z| ≤ η + 1 / k := by
  exact progression_proof hk C z η hη hb hl hm n

/-- §3.2. The uniform correlation transfer estimate in either branch. -/
theorem uniform_estimate {k m : ℕ} (hk : 0 < k) {N η δ : ℝ} (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hN : m * N / (k : ℝ) ≤ η) {z : ℝ} (t p : ℤ → ℝ)
    (ht : ∀ n, t n ∈ Set.Icc (0 : ℝ) 1) (ht' : ∀ n : ℤ, N < |(n : ℝ)| → |t n-z| ≤ δ+η)
    (hp : ∀ n : ℤ, m * |(n : ℝ)| ≤ k → |p n - t n| ≤ η)
    (A V : ℤ → Fin k → Fin k → ℝ)
    (hv : ∀ n i j, V n i j ∈ Set.Icc (0 : ℝ) 1)
    (hd : ∀ n i, V n i i = p n)
    (hg : ∀ n, |grid (V n) - z| ≤ 2*η)
    (ha : ∀ n i j, |A n i j - layout (diagonalWeight m k n) i j| ≤ η / ((k : ℝ)^2)) :
    ∀ n, |mix (A n) (V n) - t n| ≤ δ + 4*η := by
  exact layout_proof hk hη hδ hN t p ht ht' hp A V hv hd hg ha

/-- §§3, 6. A nonempty signed frequency modulo L recovers its power and its signed tuple. -/
theorem signed_frequency {P : Type} {n k : ℕ} {L : AddSubgroup Torus} {u : P → Torus} (hi : IndependentMod L u)
    {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    {w : P → ℕ} (hw : ∀ t, 0 < w t)
    {x : Fin (n+1) → P} {e : Fin (n+1) → Bool} {y : Fin (k+1) → P} {f : Fin (k+1) → Bool}
    (hx : Injective x) (hy : Injective y)
    (he : q • frequency u w x e - r • frequency u w y f ∈ L) :
    q = r ∧ ∃ σ : Fin (n+1) ≃ Fin (k+1), ∀ i, x i = y (σ i) ∧ e i = f (σ i) := by
  exact signed_proof hi hq hr hw hx hy he

/-- §§4, 6–7. Residual spectral separation from finite-vector model approximation. -/
theorem residual_separation {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [BaireSpace Y] {i : Y → X} (hi : Continuous i)
    {F : ℕ → X → Measure Torus} [∀ n x, IsFiniteMeasure (F n x)]
    (hF : ∀ n, WeakContinuous (F n)) (ha : ∀ n, DenseModels i (F n))
    (hn : ∀ y n k, n ≤ k → F n (i y) ≪ F k (i y)) :
    ∀ᶠ y in residual Y, Separated (Measure.sum fun n => F n (i y)) := by
  exact separation_proof hi hF ha hn

/-- §7. One conull set for all nonzero powers. Each has a measurable inverse there,
retaining the distribution of all dominated multiplicity functions. -/
theorem factor_powers (μ : Measure Torus)
    (ht : ∀ a ∈ rationalShifts, μ ⟂ₘ μ.map (fun x => a + x)) :
    ∃ B : Set Torus, MeasurableSet B ∧ μ Bᶜ = 0 ∧
    ∀ q : ℤ, q ≠ 0 → ∃ g : Torus → Torus, Measurable g ∧
      Set.LeftInvOn g (fun x => q • x) B ∧
      ∀ ν : Measure Torus, ν ≪ μ → ∀ f : Torus → ℕ∞, Measurable f →
        (ν.map (fun x => q • x)).map (f ∘ g) = ν.map f := by
  exact powers_proof μ ht

open scoped Topology
open AddCircle

/-- §3.1. Independent Rajchman support relative to any countable subgroup,
with disjoint pieces and decay for every measurable restriction. -/
theorem rajchman_pieces (L : AddSubgroup Torus) [Countable L] :
    HasPieces L := by
  obtain ⟨K,ρ,hc,hρ,hk,hi,hd⟩ := Raj.independent L
  have ha := Raj.diffuse hd
  obtain ⟨P,hP,hsep⟩ := Raj.pieces hc.isClosed hk
  exact ⟨K,ρ,P,hc,hρ,ha,ae_iff.mp hk,hi,fun _ h =>
    tendsto_zero_iff_norm_tendsto_zero.mpr (Raj.restrict hd h),hP,hsep⟩

/-- §3.1. A countable family of mixing systems with simple singular spectrum
for every positive power. The nonconstant carriers are simultaneously
separated, even after translation by any given countable subgroup. Each system
admits equipartitions with the uniform triangular correlation estimate. -/
theorem mixing_systems (L : AddSubgroup Torus) [Countable L] :
    ∃ μ τ B, Raj.IsFamily L μ τ B ∧ ∀ i, Raj.HasLayout (μ i) := by
  exact Raj.family L

end SpectralMultiplicity
