module
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
open MeasureTheory MeasurableSpace Set Filter
theorem SimplexRemoval.realCharZero : CharZero ℝ :=
  @IsStrictOrderedRing.toCharZero ℝ Real.semiring Real.partialOrder Real.instIsStrictOrderedRing

namespace SimplexRemoval
section
variable {Ω I J : Type*} {m : MeasurableSpace Ω}
variable {μ ν : Measure[m] Ω} [IsProbabilityMeasure μ]
variable {F : Finset J → MeasurableSpace Ω}

noncomputable def hit (T : Set Ω) : Ω → ℝ := T.indicator (fun _ => 1)

def Relative (μ : Measure[m] Ω) (F R L : MeasurableSpace Ω) : Prop :=
  ∀ D, MeasurableSet[F] D → μ[hit D | R] =ᵐ[μ] μ[hit D | L]

def LocalAC (μ ν : Measure[m] Ω) (r : MeasurableSpace Ω) : Prop :=
  ∀ T, MeasurableSet[r] T → μ T = 0 → ν T = 0

def Positive (μ ν : Measure[m] Ω) (r : I → MeasurableSpace Ω) : Prop :=
  ∀ E : I → Set Ω, (∀ i, MeasurableSet[r i] (E i)) →
    0 < ν (⋂ i, E i) → 0 < μ (⋂ i, E i)

abbrev lower (F : Finset J → MeasurableSpace Ω) (S : Finset J) :=
  ⨆ T, ⨆ (_ : T ⊂ S), F T

abbrev others (F : Finset J → MeasurableSpace Ω) (S : Finset J) :=
  ⨆ T : Finset J, ⨆ (_ : T.card ≤ S.card ∧ ¬ S ⊆ T), F T

theorem positive_intersection [Fintype I] (e : I → Finset J) (mono : Monotone F)
    (bound : ∀ S, F S ≤ m)
    (indep : ∀ S, (∃ i, S ⊆ e i) → Relative μ (F S) (others F S) (lower F S))
    (dom : ∀ i, LocalAC μ ν (F (e i))) :
    Positive μ ν (fun i => F (e i)) := by
  sorry

end

section
open Finset
variable {X I Y : Type*} [Fintype X] [Fintype I] [Fintype Y] [DecidableEq Y]

noncomputable def load (π : I → X → Y) (w : X → ℝ) (i : I) (y : Y) :=
  ∑ x, if π i x = y then w x else 0

theorem dichotomy [Nonempty I] (π : I → X → Y) (S : Finset X) (c : I → Y → ℝ)
    (hc : ∀ i y, 0 ≤ c i y) {ε : ℝ} (hε : 0 < ε) :
    (∃ B : I → Finset Y, (∀ x ∈ S, ∃ i, π i x ∈ B i) ∧ (∑ i, ∑ y ∈ B i, c i y) < ε) ∨
    (∃ q : X → ℝ, (∀ x, 0 ≤ q x) ∧ (∀ x ∉ S, q x = 0) ∧ (∑ x, q x) = 1 ∧
        ∀ i y, load π q i y ≤ (Fintype.card I : ℝ) / ε * c i y) := by
  sorry

end

namespace AP
open Finset
open scoped BigOperators
variable {J R : Type*} [Fintype J] [DecidableEq J] [CommRing R] [Fintype R] [DecidableEq R]

def coord (c : J → R) (x : J → R) := ∑ j, c j * x j
def total (x : J → R) := ∑ j, x j
def form (c : J → R) (i : J) (x : J → R) := coord c x - c i * total x

def Test (k : J) (g : (J → R) → ℝ) :=
  ∀ (x : J → R) (z : R), g (x + Pi.single k z) = g x

noncomputable def slice (c : J → R) (f : R → ℝ) (x : J → R) :=
  if total x = 0 then (Fintype.card R : ℝ) * f (coord c x) else 0

attribute [local instance] SimplexRemoval.realCharZero in
noncomputable def density (c : J → R) (f : R → ℝ) (x : J → R) :=
  slice c f x / (𝔼 a, f a)

def OnFaces (c : J → R) (A : Set R) (q : (J → R) → ℝ) : Prop :=
  ∀ x, q x ≠ 0 → ∀ i, form c i x ∈ A

attribute [local instance] SimplexRemoval.realCharZero in
def Marginals (c : J → R) (ν : R → ℝ) (M : ℝ) (q : (J → R) → ℝ) : Prop :=
  ∀ k, ∀ g : (J → R) → ℝ, Test k g → (∀ x, 0 ≤ g x) →
    (𝔼 x, q x * g x) ≤ M * 𝔼 x, ν (form c k x) * g x

attribute [local instance] SimplexRemoval.realCharZero in
def Removal (c : J → R) (ν : R → ℝ) (M γ : ℝ) : Prop :=
  ∀ (A : Set R) (q : (J → R) → ℝ), (∀ x, 0 ≤ q x) → (𝔼 x, q x) = 1 →
    OnFaces c A q → Marginals c ν M q →
    γ ≤ 𝔼 x, ∏ i, A.indicator ν (form c i x)

theorem hyperplane {c : J → R} {i j : J} (hc : c j = c i + 1)
    {ν f : R → ℝ} (hf : ∀ a, 0 ≤ f a) (hν : ∀ a, f a ≤ ν a)
    {A : Set R} (ha : ∀ a, f a ≠ 0 → a ∈ A) {δ : ℝ}
    (hδ : 0 < δ) (hav : δ ≤ 𝔼 a, f a) :
    (∀ x, 0 ≤ density c f x) ∧ (𝔼 x, density c f x) = 1 ∧
    OnFaces c A (density c f) ∧ Marginals c ν (1/δ) (density c f) := by
  sorry

theorem transfer {c : J → R} {i j : J} (hc : c j = c i + 1)
    {ν f : R → ℝ} (hf : ∀ a, 0 ≤ f a) (hν : ∀ a, f a ≤ ν a)
    {δ γ : ℝ} (hδ : 0 < δ) (hav : δ ≤ 𝔼 a, f a) (ht : (𝔼 a, ν a) ≤ 2)
    (remove : Removal c ν (1/(δ/2)) γ) :
    (δ/4)^Fintype.card J * γ ≤ 𝔼 a, 𝔼 d, ∏ k, f (a + c k * d) := by
  sorry

theorem nonconstant {c : J → R} {i j : J} (hc : c j = c i + 1)
    {ν f : R → ℝ} (hf : ∀ a, 0 ≤ f a) (hν : ∀ a, f a ≤ ν a)
    {δ γ : ℝ} (hδ : 0 < δ) (hav : δ ≤ 𝔼 a, f a) (ht : (𝔼 a, ν a) ≤ 2)
    (remove : Removal c ν (1/(δ/2)) γ)
    (diag : (𝔼 a, f a ^ Fintype.card J / Fintype.card R) < (δ/4)^Fintype.card J * γ) :
    ∃ a d, d ≠ (0 : R) ∧ ∀ k, 0 < f (a + c k * d) := by
  sorry

end AP
noncomputable section
namespace Box
open Finset Function Topology
open scoped BigOperators
variable {J X : Type} [Fintype J] [DecidableEq J] [Fintype X]

abbrev Pair (J X : Type) := (J → X) × (J → X)
abbrev Family (J X : Type) := J → (J → X) → ℝ
abbrev Pattern (J : Type) := J → Finset (Finset J)
def Valid (P : Pattern J) := ∀ i, ∀ S ∈ P i, i ∉ S
def Face (j : J) (f : (J → X) → ℝ) := ∀ x z, f (update x j z) = f x
def mix (p : Pair J X) (S : Finset J) (i : J) := if i ∈ S then p.2 i else p.1 i
def copies (P : Pattern J) (f : Family J X) (i : J) (p : Pair J X) :=
  ∏ S ∈ P i, f i (mix p S)
def many (P : Pattern J) (f : Family J X) (p : Pair J X) := ∏ i, copies P f i p

attribute [local instance] SimplexRemoval.realCharZero in
def val (P : Pattern J) (f : Family J X) := 𝔼 p, many P f p
def Bit (g : (J → X) → ℝ) := ∀ x, g x = 0 ∨ g x = 1
attribute [local instance] SimplexRemoval.realCharZero in
def observe (m : Family J X) (a : (J → X) → ℝ) := 𝔼 x, (∏ j, m j x) * a x
section
variable {Y : ℕ → Type} [∀ n, Fintype (Y n)]
structure LinearForms (F : Filter ℕ) (m : ∀ n, Family J (Y n)) : Prop where
  nn : ∀ n i x, 0 ≤ m n i x
  face : ∀ n i, Face i (m n i)
  lin : ∀ P : Pattern J, Valid P → Tendsto (fun n => val P (m n)) F (𝓝 1)

end
end Box
namespace Stone
open Box
open scoped BigOperators
variable {J : Type} [Fintype J] [DecidableEq J]

structure Supported {Y : Type} [Fintype Y] (m A : Family J Y) (q : (J → Y) → ℝ) (M : ℝ) : Prop where
  faces : ∀ i, Face i (A i)
  bit : ∀ i, Bit (A i)
  nn : ∀ x, 0 ≤ q x
  prob : (𝔼 x, q x) = 1
  support : ∀ x, q x ≠ 0 → ∀ i, A i x = 1
  dom : ∀ i, ∀ g : (J → Y) → ℝ, Face i g → (∀ x, 0 ≤ g x) →
    (𝔼 x, q x * g x) ≤ M * 𝔼 x, m i x * g x

def simplex {Y : Type} [Fintype Y] (m A : Family J Y) :=
  observe m (fun x => ∏ i, A i x)

def Near {Y : Type} [Fintype Y] (m : Family J Y) (ε : ℝ) :=
  (∀ i x, 0 ≤ m i x) ∧ (∀ i, Face i (m i)) ∧ ∀ P : Pattern J, Valid P → |val P m - 1| < ε

theorem two_measures (J : Type) [Fintype J] [DecidableEq J] {M : ℝ} (p : 0 ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (Y : Type) [Fintype Y] [Nonempty Y] (m A : Family J Y)
      (q : (J → Y) → ℝ), Near m ε → Supported m A q M → ε ≤ simplex m A := by
  sorry

theorem simplex_removal (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] {η : ℝ} (p : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (Y : Type) [Fintype Y] [Nonempty Y] (m A : Family J Y),
      Near m ε → (∀ i, Face i (A i)) → (∀ i, Bit (A i)) → simplex m A < ε →
      ∃ B : Family J Y, (∀ i, Face i (B i)) ∧ (∀ i, Bit (B i)) ∧ (∀ i x, B i x ≤ A i x) ∧
        (∀ x, (∀ i, A i x = 1) → ∃ i, B i x = 1) ∧ (∑ i, 𝔼 x, m i x * B i x) < η := by
  sorry

end Stone
namespace AP
open Box Finset
open scoped BigOperators
variable {J : Type} [Fintype J] [DecidableEq J]

theorem majorant_progressions {X : ℕ → Type} [∀ n, CommRing (X n)] [∀ n, Fintype (X n)]
    {c : ∀ n, J → X n} {i j : J} (hc : ∀ n, c n j = c n i + 1)
    {ν : ∀ n, X n → ℝ} (l : LinearForms atTop (fun n k x => ν n (form (c n) k x)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∀ f : X n → ℝ,
      (∀ a, 0 ≤ f a) → (∀ a, f a ≤ ν n a) → δ ≤ 𝔼 a, f a →
        ε ≤ (𝔼 a, 𝔼 d, ∏ k, f (a + c n k * d)) ∧
        ((𝔼 a, f a ^ Fintype.card J / Fintype.card (X n)) < ε →
          ∃ a d, d ≠ (0 : X n) ∧ ∀ k, 0 < f (a + c n k * d)) := by
  sorry

end AP
namespace Sieve

theorem green_tao {B : Set ℕ} (h : ∀ n ∈ B, Nat.Prime n)
    (b : 0 < limsup (fun y : ℕ => ((B ∩ Set.Icc 1 y).ncard:ℝ) / y.primeCounting) atTop)
    (k : ℕ) :
    ∃ a s : ℕ, 0 < s ∧ ∀ i < k, a+i*s ∈ B := by
  sorry

theorem szemeredi {δ : ℝ} (p : 0 < δ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 n → δ*n ≤ B.card →
      ∃ a s : ℕ, 0 < s ∧ ∀ i < k, a+i*s ∈ B := by
  sorry

end Sieve
end
end SimplexRemoval
