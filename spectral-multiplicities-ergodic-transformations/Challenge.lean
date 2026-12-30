module

public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Function.L2Space

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Basic.Countable.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Regular
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.NumberTheory.PrimesCongruentOne
public import Mathlib.Topology.Baire.Lemmas

@[expose] public noncomputable section

namespace SpectralMultiplicity
open Classical Module MeasureTheory Measure Function Finset Filter
open scoped RealInnerProductSpace

/-- Count the retained dimensions in §5, using one enumeration of the orbit. -/
def retained {B : Type} [AddCommGroup B] (m : ℕ) (v : B ≃+ B) (D : AddSubgroup B) (b : B) :=
  let r := Function.minimalPeriod v b
  (m.lcm r / r) * ((Finset.range r).filter (fun n => v^[n] b ∈ D)).card

/-- Fibrewise relations for one character orbit of length r. L is the
lattice action, T shifts its coordinates and the character projections P.
The spectral hypothesis on lattice differences appears as 'free'. -/
structure Fibre (m r : ℕ) [NeZero m] [NeZero r] (H : Type)
    [AddCommGroup H] [Module ℂ H] where
  T : H ≃ₗ[ℂ] H
  L : ZMod m → End ℂ H
  P : ZMod r → End ℂ H
  commute : ∀ i j x, L i (L j x) = L j (L i x)
  preserves : ∀ i j x, L i (P j x) = P j (L i x)
  shiftL : ∀ i x, L i (T x) = T (L (i-1) x)
  shiftP : ∀ j x, P j (T x) = T (P (j-1) x)
  free : ∀ i, i ≠ 0 → ∀ x, x ≠ 0 → L 0 x ≠ L i x
  complete : ∑ j, P j = 1
  project : ∀ i j x, P i (P j x) = if i = j then P j x else 0

namespace Fibre
variable {m r : ℕ} [NeZero m] [NeZero r]
variable {H : Type} [AddCommGroup H] [Module ℂ H]
variable (F : Fibre m r H)

/-- Projection retaining the designated characters. -/
def projection (s : Finset (ZMod r)) := ∑ j ∈ s, F.P j

end Fibre

/-- Retained labels in an orbit parametrized from b. -/
def labels {B : Type} [AddCommGroup B] (v : B ≃+ B) (D : AddSubgroup B)
    (b : B) (r : ℕ) [NeZero r] : Finset (ZMod r) :=
  Finset.univ.filter fun k => v^[k.val] b ∈ D

/-- Every realization attains the same retained dimensions, independently of
the choice of model for each orbit. -/
def occurs {B : Type} [AddCommGroup B] (m : ℕ) [NeZero m]
    (v : B ≃+ B) (D : AddSubgroup B) (k : ℕ) : Prop :=
  ∃ (b : B) (r : ℕ) (_ : NeZero r), b ∈ D ∧ r = Function.minimalPeriod v b ∧
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Module ℂ H) (_ : FiniteDimensional ℂ H)
      (_ : Nontrivial H) (F : Fibre m r H), finrank ℂ H ≤ m.lcm r ∧
      finrank ℂ (LinearMap.range (F.projection (labels v D b r))) = k

section
variable {H Ω : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def average {k : ℕ} (f : Ω → H) (a : Fin k → Ω) :=
  (k : ℝ)⁻¹ • ∑ j, f (a j)

end

section
variable {k : ℕ}

def grid (V : Fin k → Fin k → ℝ) : ℝ :=
  (∑ i, ∑ j, V i j) / ((k : ℝ)^2)

def layout (a : ℝ) (i j : Fin k) :=
  (if i = j then a / k else 0) + (1-a) / ((k : ℝ)^2)

def mix (A V : Fin k → Fin k → ℝ) := ∑ i, ∑ j, A i j * V i j

end

def diagonalWeight (m k : ℕ) (n : ℤ) := max (1 - (m : ℝ) * |(n : ℝ)| / k) 0

abbrev Torus := AddCircle (1 : ℝ)

/-- Rational translations other than the identity. -/
def rationalShifts : Set Torus := {a | a ≠ 0 ∧ ∃ k : ℕ, 0 < k ∧ k • a = 0}

section
variable {P : Type} {n : ℕ}

def evaluate (u : P → Torus) : (P →₀ ℤ) →+ Torus :=
  Finsupp.liftAddHom fun t => zmultiplesHom Torus (u t)

/-- No nonzero combination of the atoms can lie in the rotation group L. -/
def IndependentMod (L : AddSubgroup Torus) (u : P → Torus) :=
  ∀ c, evaluate u c ∈ L → c = 0

def sign (b : Bool) : ℤ := if b then 1 else -1

def frequency (u : P → Torus) (w : P → ℕ) (x : Fin n → P) (e : Fin n → Bool) : Torus :=
  ∑ i, sign (e i) • (w (x i) • u (x i))

/-- Pure rotations excluded, but arbitrary angular offset in L allowed. -/
def carrier (L : AddSubgroup Torus) (u : P → Torus) (w : P → ℕ) : Set Torus :=
  ⋃ n : ℕ, ⋃ l : L, ⋃ e : Fin (n+1) → Bool,
    (fun x => l.val + frequency u w x e) '' {x | Injective x}

end

def NoTorsion (L : AddSubgroup Torus) :=
  ∀ a ∈ L, ∀ n : ℕ, 0 < n → n • a = 0 → a = 0

/-- A compact alphabet of independent points modulo a countable torsion-free
group of rotations. Weighting accommodates the different lattice ranks. -/
def SignedCarrier (S : Set Torus) : Prop :=
  ∃ (P : Type) (_ : TopologicalSpace P) (_ : T2Space P) (_ : CompactSpace P)
    (_ : SecondCountableTopology P) (u : P → Torus) (w : P → ℕ) (L : AddSubgroup Torus),
    Countable L ∧ NoTorsion L ∧ IndependentMod L u ∧ Continuous u ∧ Continuous w ∧
    (∀ t, 0 < w t) ∧ S = carrier L u w

abbrev power (q : ℕ) (μ : Measure Torus) := μ.map (fun x => q • x)

def Separated (μ : Measure Torus) : Prop :=
  (μ ⟂ₘ addHaar) ∧ (∀ a ∈ rationalShifts, μ ⟂ₘ μ.map (fun x => a+x)) ∧
  ∀ q r : ℕ, 0 < q → 0 < r → q ≠ r → power q μ ⟂ₘ power r μ

section
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The mass assigned to a projection by a weighted sequence of unit-ball
test vectors. The choice of positive summable weights is arbitrary. -/
def defect (a : ℕ → ℝ) (v : ℕ → H) (Q : H →ₗ[ℂ] H) : ℝ :=
  ∑' j, a j * ‖Q (v j)‖^2

end

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def WeakContinuous (F : X → Measure Torus) :=
  ∀ f : C(Torus, ℝ), Continuous fun x => ∫ t, f t ∂F x

/-- At one finite stage. In the application A consists of elementary tensors
having at least one centered factor. The action input only tests finitely
many of them, and need not bound any entire spectral measure by ε. -/
def DenseModels (i : Y → X) (F : X → Measure Torus) :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : NormedSpace ℂ H)
    (A : Set H) (v : ℕ → H) (a : ℕ → ℝ),
    Dense (Submodule.span ℂ A : Set H) ∧ (∀ n, ‖v n‖ ≤ 1) ∧ Summable a ∧
    ∀ U : Set Y, IsOpen U → U.Nonempty → ∀ s : Finset H, (∀ x ∈ s, x ∈ A) →
    ∀ δ : ℝ, 0 < δ → ∃ x ∈ closure (i '' U), ∃ (S : Set Torus) (Q : H →ₗ[ℂ] H),
      SignedCarrier S ∧ (∀ z, ‖Q z‖ ≤ ‖z‖) ∧ (∀ z ∈ s, ‖Q z‖ < δ) ∧
      (F x).real Sᶜ ≤ defect a v Q

end

/-- §2. A single torsion group realizes all orbit counts, with nested subgroups. -/
theorem universal_orbits (m : ℕ) (hm : 0 < m) :
    ∃ (B : Type) (_ : AddCommGroup B) (v : B ≃+ B) (D : Set ℕ → AddSubgroup B),
      Countable B ∧ (∀ b : B, ∃ n : ℕ, 0 < n ∧ n • b = 0) ∧
      (∀ b, 0 < Function.minimalPeriod v b) ∧ Monotone D ∧
      ∀ E : Set ℕ, m ∈ E → 0 ∉ E →
        (∀ b ∈ D E, b ≠ 0 → m ∣ Function.minimalPeriod v b) ∧
        E = retained m v (D E) '' (D E : Set B) := by
  sorry

/-- §5.1. The generic upper bound forces the exact fibre and retained ranks. -/
theorem fibre_rank {m r : ℕ} [NeZero m] [NeZero r]
    {H : Type} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    (F : Fibre m r H) [Nontrivial H] (hu : finrank ℂ H ≤ m.lcm r) :
    finrank ℂ H = m.lcm r ∧ ∀ s : Finset (ZMod r),
      finrank ℂ (LinearMap.range (F.projection s)) = m.lcm r / r * s.card := by
  sorry

/-- §§2, 5.1. All positive integer sets containing m occur as retained fibre ranks. -/
theorem rank_realization (m : ℕ) [NeZero m] :
    ∃ (B : Type) (_ : AddCommGroup B) (v : B ≃+ B) (D : Set ℕ → AddSubgroup B),
      Countable B ∧ (∀ b : B, ∃ n : ℕ, 0 < n ∧ n • b = 0) ∧
      (∀ b, 0 < Function.minimalPeriod v b) ∧ Monotone D ∧
      ∀ E : Set ℕ, m ∈ E → 0 ∉ E → E = {k | occurs m v (D E) k} := by
  sorry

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
  sorry

/-- §3.2. The separated-time estimate for the Bernoulli branch. -/
theorem separated_times {k : ℕ} (hk : 0 < k) (C : ℤ → ℝ) (z η : ℝ) (hη : 0 ≤ η)
    (hb : ∀ n, |C n - z| ≤ 1) {M l : ℤ} (hl : 2*M < l)
    (hm : ∀ n, M < |n| → |C n - z| ≤ η) (n : ℤ) :
    |grid (k := k) (fun i j => C (n + l * ((i.val : ℤ)-j.val))) - z| ≤ η + 1 / k := by
  sorry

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
  sorry

/-- §§3, 6. A nonempty signed frequency modulo L recovers its power and its signed tuple. -/
theorem signed_frequency {P : Type} {n k : ℕ} {L : AddSubgroup Torus} {u : P → Torus} (hi : IndependentMod L u)
    {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    {w : P → ℕ} (hw : ∀ t, 0 < w t)
    {x : Fin (n+1) → P} {e : Fin (n+1) → Bool} {y : Fin (k+1) → P} {f : Fin (k+1) → Bool}
    (hx : Injective x) (hy : Injective y)
    (he : q • frequency u w x e - r • frequency u w y f ∈ L) :
    q = r ∧ ∃ σ : Fin (n+1) ≃ Fin (k+1), ∀ i, x i = y (σ i) ∧ e i = f (σ i) := by
  sorry

/-- §§4, 6–7. Residual spectral separation from finite-vector model approximation. -/
theorem residual_separation {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [BaireSpace Y] {i : Y → X} (hi : Continuous i)
    {F : ℕ → X → Measure Torus} [∀ n x, IsFiniteMeasure (F n x)]
    (hF : ∀ n, WeakContinuous (F n)) (ha : ∀ n, DenseModels i (F n))
    (hn : ∀ y n k, n ≤ k → F n (i y) ≪ F k (i y)) :
    ∀ᶠ y in residual Y, Separated (Measure.sum fun n => F n (i y)) := by
  sorry

/-- §7. One conull set for all nonzero powers. Each has a measurable inverse there,
retaining the distribution of all dominated multiplicity functions. -/
theorem factor_powers (μ : Measure Torus)
    (ht : ∀ a ∈ rationalShifts, μ ⟂ₘ μ.map (fun x => a + x)) :
    ∃ B : Set Torus, MeasurableSet B ∧ μ Bᶜ = 0 ∧
    ∀ q : ℤ, q ≠ 0 → ∃ g : Torus → Torus, Measurable g ∧
      Set.LeftInvOn g (fun x => q • x) B ∧
      ∀ ν : Measure Torus, ν ≪ μ → ∀ f : Torus → ℕ∞, Measurable f →
        (ν.map (fun x => q • x)).map (f ∘ g) = ν.map f := by
  sorry

open scoped Topology
open AddCircle

def HasPieces (L : AddSubgroup Torus) :=
    ∃ (K : Set Torus) (ρ : Measure Torus) (P : ℕ → Set Torus),
      IsCompact K ∧ IsProbabilityMeasure ρ ∧ NullSingletonClass ρ ∧ ρ Kᶜ = 0 ∧
      IndependentMod L (fun x : K => x.val) ∧
      (∀ B : Set Torus, MeasurableSet B →
        Tendsto (fun n : ℤ => ∫ x in B, fourier n x ∂ρ) cofinite (𝓝 0)) ∧
      (∀ i, IsCompact (P i) ∧ P i ⊆ K ∧ 0 < ρ (P i)) ∧ Pairwise (Disjoint on P)

/-- §3.1. Independent Rajchman support relative to any countable subgroup,
with disjoint pieces and decay for every measurable restriction. -/
theorem rajchman_pieces (L : AddSubgroup Torus) [Countable L] :
    HasPieces L := by
  sorry

namespace Raj

abbrev PhaseShift := ℤ → Circle

def timeShift (n : ℤ) (x : PhaseShift) : PhaseShift := fun i => x (n+i)

/-- The Koopman representation at a positive power, constants included.
Evaluation at the atom of mass one agrees with integration. -/
def SimpleAt (μ : Measure PhaseShift) (mp : ∀ i, MeasurePreserving (timeShift i) μ μ)
    (q : ℕ) (τ : Measure Torus) (B : Set Torus) :=
  IsFiniteMeasure τ ∧ τ {0} = 1 ∧ 0 < τ {0}ᶜ ∧
  MeasurableSet B ∧ 0 ∉ B ∧ volume B = 0 ∧ τ (insert 0 B)ᶜ = 0 ∧
  ∃ U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 τ,
    (∀ f, U f 0 = ∫ x, f x ∂μ) ∧
    ∀ n : ℤ, ∀ f, ∀ᵐ t ∂τ, U (Lp.compMeasurePreserving _ (mp (n*q)) f) t =
      fourier n t * U f t

def IsFamily (L : AddSubgroup Torus) (μ : ℕ → Measure PhaseShift)
    (τ : ℕ → ℕ → Measure Torus) (B : ℕ → ℕ → Set Torus) :=
  (∀ i, IsProbabilityMeasure (μ i) ∧ NullSingletonClass (μ i) ∧
    ∃ mp : ∀ n, MeasurePreserving (timeShift n) (μ i) (μ i),
      (∀ f g : Lp ℂ 2 (μ i),
        Tendsto (fun n => inner ℂ f (Lp.compMeasurePreserving _ (mp n) g))
          cofinite (𝓝 ((∫ x, g x ∂(μ i)) * (starRingEnd ℂ) (∫ x, f x ∂(μ i))))) ∧
      ∀ q : ℕ, 0 < q → SimpleAt (μ i) mp q (τ i q) (B i q)) ∧
  (∀ i j q r, 0 < q → 0 < r → ∀ s ∈ B i q, ∀ t ∈ B j r,
    s - t ∈ L → i = j ∧ q = r ∧ s = t)

def HasLayout (μ : Measure PhaseShift) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ η : ℝ, 0 < η →
    ∃ Y : Fin k → Set PhaseShift,
      (∀ i, MeasurableSet (Y i) ∧ μ.real (Y i) = 1/(k:ℝ)) ∧
      Pairwise (Disjoint on Y) ∧ (⋃ i, Y i) = Set.univ ∧
      ∀ i j n, |μ.real (Y i ∩ timeShift n ⁻¹' Y j) -
        layout (diagonalWeight 1 k n) i j| ≤ η / ((k:ℝ)^2)

end Raj

/-- §3.1. A countable family of mixing systems with simple singular spectrum
for every positive power. The nonconstant carriers are simultaneously
separated, even after translation by any given countable subgroup. Each system
admits equipartitions with the uniform triangular correlation estimate. -/
theorem mixing_systems (L : AddSubgroup Torus) [Countable L] :
    ∃ μ τ B, Raj.IsFamily L μ τ B ∧ ∀ i, Raj.HasLayout (μ i) := by
  sorry

end SpectralMultiplicity
