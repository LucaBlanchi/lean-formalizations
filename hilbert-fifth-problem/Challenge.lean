module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Algebra.Group.Pointwise

@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical
open scoped Pointwise ENNReal Manifold ContDiff
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

def letters (Q : Set G) (l : List G) := ∀ g ∈ l, g ∈ Q
def cost (w : G → ℝ) (l : List G) := (l.map w).sum

structure Cut (U Q : Set G) (w : G → ℝ) (a : ℝ) : Prop where
  pos : 0 < a
  nonneg : ∀ g ∈ Q, 0 ≤ w g
  sym : ∀ g ∈ Q, g⁻¹ ∈ Q ∧ w g⁻¹ = w g
  inside : ∀ l, letters Q l → cost w l < a → l.prod ∈ U

structure Window (U : Set G) : Prop where
  openSet : IsOpen U
  sym : U⁻¹ = U
  one : (1:G) ∈ U
  compact : IsCompact (closure U)

def Control (U V Q : Set G) (w : G → ℝ) (a ε : ℝ) (f : G → ℝ) :=
  f 1 = 1 ∧ (∀ x ∉ U^3, f x = 0) ∧
  ∀ q ∈ Q, ∀ x : G, ∀ n : ℕ, (∀ i < n, q^i ∈ V) →
    n*|f (q*x) - f x| ≤ 2 + n*(ε*(w q/a))

def powerExit (U : Set G) (x : G) := sInf {i : ℕ | x^i ∉ U}
def norm (U : Set G) (x : G) := 1 / (powerExit U x : ℝ)
def Isolated (U : Set G) := ∀ g : G, g ≠ 1 → ∃ j : ℕ, g^j ∉ (closure U)^3

def cage (V : Set G) := {x | ∀ k : ℤ, x^k ∈ V}

theorem separation [CompactSpace G] {h : G} (ne : h ≠ 1) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E),
      FiniteDimensional ℝ E ∧
      ∃ ρ : G → E → E, Continuous (fun p : G × E => ρ p.1 p.2) ∧
        (∀ x, ρ 1 x = x) ∧ (∀ g k x, ρ (g*k) x = ρ g (ρ k x)) ∧
        (∀ g x, ‖ρ g x‖ = ‖x‖) ∧ (∀ g x y, ρ g (x+y) = ρ g x + ρ g y) ∧
        (∀ g (r : ℝ) x, ρ g (r • x) = r • ρ g x) ∧ ∃ x, ρ h x ≠ x := by
  sorry

def HasLie (G : Type) [Group G] [TopologicalSpace G] :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (_ : ChartedSpace E G), LieGroup 𝓘(ℝ,E) ∞ G

theorem hilbertFifth (n : ℕ) [ChartedSpace (Fin n → ℝ) G] : HasLie G := by
  sorry

/-- The output smooth atlas has the original dimension. -/
theorem hilbertDimension (n : ℕ) [ChartedSpace (Fin n → ℝ) G] :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (_ : ChartedSpace E G),
      Module.finrank ℝ E = n ∧ LieGroup 𝓘(ℝ,E) ∞ G := by
  sorry

variable [LocallyCompactSpace G] {U : Set G}

theorem cyclic (u : Window U) {ε : ℝ} (p : 0 < ε) :
    ∃ V ∈ 𝓝 (1:G), ∀ (Q : Set G) (w : G → ℝ) (a : ℝ), Cut U Q w a →
      ∃ f : G → ℝ, Control U V Q w a ε f := by
  sorry

theorem triangle (u : Window U) (s : Isolated U) :
    ∃ c : ℝ, 0 < c ∧ ∀ l : List G, c*norm U l.prod ≤ cost (norm U) l := by
  sorry

theorem finiteTrapping (u : Window U) (m : ℕ) (hm : 0 < m) :
    ∃ V ∈ 𝓝 (1:G), V⁻¹ = V ∧ ∀ Q : Set G, 1 ∈ Q → (∀ q ∈ Q, q⁻¹ ∈ Q) →
      (∀ q ∈ Q, ∀ i : ℕ, q^i ∈ V) → ∀ n : ℕ, 0 < n → Q^n ⊆ U → Q^(m*n) ⊆ U^3 := by
  sorry

theorem subgroupTrapping (u : U ∈ 𝓝 (1:G)) :
    ∃ V : Set G, Window V ∧ IsCompact ((Subgroup.closure (cage V)).topologicalClosure : Set G) ∧
      ((Subgroup.closure (cage V)).topologicalClosure : Set G) ⊆ U := by
  sorry

theorem nssQuotient (u : U ∈ 𝓝 (1:G)) :
    ∃ D : Subgroup G, IsOpen (D : Set G) ∧ ∃ N : Subgroup D, ∃ _ : N.Normal,
      IsCompact (N : Set D) ∧ (N.map D.subtype : Set G) ⊆ U ∧
      ∃ V ∈ 𝓝 (1 : D ⧸ N), ∀ x : D ⧸ N, (∀ n : ℤ, x^n ∈ V) → x = 1 := by
  sorry

def NSS (G : Type) [Group G] [TopologicalSpace G] :=
  ∃ V ∈ 𝓝 (1 : G), ∀ x : G, (∀ n : ℤ, x^n ∈ V) → x = 1

theorem noSmallLie (h : NSS G) : HasLie G := by
  sorry

theorem gleasonYamabe (u : U ∈ 𝓝 (1:G)) :
    ∃ D : Subgroup G, IsOpen (D : Set G) ∧ ∃ N : Subgroup D, ∃ _ : N.Normal,
      IsCompact (N : Set D) ∧ (N.map D.subtype : Set G) ⊆ U ∧ HasLie (D ⧸ N) := by
  sorry

end Gleason
