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

open scoped Topology
open AddCircle

def HasPieces (L : AddSubgroup Torus) :=
    ∃ (K : Set Torus) (ρ : Measure Torus) (P : ℕ → Set Torus),
      IsCompact K ∧ IsProbabilityMeasure ρ ∧ NullSingletonClass ρ ∧ ρ Kᶜ = 0 ∧
      IndependentMod L (fun x : K => x.val) ∧
      (∀ B : Set Torus, MeasurableSet B →
        Tendsto (fun n : ℤ => ∫ x in B, fourier n x ∂ρ) cofinite (𝓝 0)) ∧
      (∀ i, IsCompact (P i) ∧ P i ⊆ K ∧ 0 < ρ (P i)) ∧ Pairwise (Disjoint on P)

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

end Raj

end SpectralMultiplicity
