module
public import Mathlib.Topology.Order.Compact
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.Chain
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
noncomputable section
namespace Cheeger
open Finset Classical Filter
variable {G : Type} [Group G]

def outside (s : G) (F : Finset G) : ℝ := (F.filter fun g => s*g ∉ F).card

def boundary (t a : G) (F : Finset G) : ℝ :=
  outside t F + outside t⁻¹ F + outside a F + outside a⁻¹ F

def EdgeCheeger (t a : G) (c : ℝ) :=
  IsGLB {x | ∃ F : Finset G, F.Nonempty ∧ boundary t a F / (4 * F.card) = x} c

def Marked (t a : G) :=
  t ≠ 1 ∧ a ≠ 1 ∧ t ≠ t⁻¹ ∧ a ≠ a⁻¹ ∧ t ≠ a ∧ t ≠ a⁻¹ ∧
  Subgroup.closure ({t,a} : Set G) = ⊤

def cost (S F : Finset G) := ∑ s ∈ S, outside s F

def GoodMark (S : Finset G) :=
  1 ∉ S ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧ Subgroup.closure (S : Set G) = ⊤

def Spectrum (d : ℕ) (c : ℝ) :=
  ∃ (H : Type) (_ : Group H) (S : Finset H), GoodMark S ∧ S.card = d ∧
    IsGLB {x | ∃ F : Finset H, F.Nonempty ∧ cost S F / (d * (F.card : ℝ)) = x} c

theorem degree_four (c : ℝ) (lo : 1/4 ≤ c) (hi : c ≤ 1/2) :
    ∃ (H : Type) (_ : Group H) (t a : H), Marked t a ∧ EdgeCheeger t a c := by
  sorry

theorem quantitative {d : ℕ} (hd : 6 ≤ d) {c : ℝ} (lo : 1 ≤ d*c) (hi : d*c ≤ d-4) :
    Spectrum d c := by
  sorry

theorem compact_intervals {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ c ∈ Set.Icc a b, Spectrum d c := by
  sorry

theorem spectrum_iff (c : ℝ) : (∃ d : ℕ, 2 ≤ d ∧ Spectrum d c) ↔ 0 ≤ c ∧ c < 1 := by
  sorry

theorem quotient_cheeger :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (s b : G) (q : G →* H),
      Group.IsFinitelyPresented G ∧ Group.IsFinitelyPresented H ∧
      Marked s b ∧ Marked (q s) (q b) ∧ Function.Surjective q ∧
      Nonempty (q.ker ≃* FreeGroup (Fin 4)) ∧ EdgeCheeger s b (1/3) ∧
      EdgeCheeger (q s) (q b) (1/3) := by
  sorry

namespace Speed

inductive Path (S : Finset G) : ℕ → G → Prop
  | nil : Path S 0 1
  | step {n g s} : s ∈ S → Path S n g → Path S (n+1) (s*g)

def length (S : Finset G) (g : G) : ℕ := sInf {n | Path S n g}

def mean (S : Finset G) : ℕ → (G → ℝ) → ℝ
  | 0, f => f 1
  | n+1, f => mean S n fun g => (∑ s ∈ S, f (s*g)) / S.card

def HasSpeed (S : Finset G) (v : ℝ) :=
  Tendsto (fun n : ℕ => mean S n (fun g => length S g) / n) atTop (nhds v)

def PairAt (d : ℕ) (c v : ℝ) :=
  ∃ (H : Type) (_ : Group H) (S : Finset H), GoodMark S ∧ S.card = d ∧
    IsGLB {x | ∃ E : Finset H, E.Nonempty ∧ cost S E / (d * (E.card : ℝ)) = x} c ∧
    HasSpeed S v

def SolvableAt (d : ℕ) (v : ℝ) :=
  ∃ (H : Type) (_ : Group H) (S : Finset H), GoodMark S ∧ S.card = d ∧
    derivedSeries H 5 = ⊥ ∧
    IsGLB {x | ∃ E : Finset H, E.Nonempty ∧ cost S E / (d * (E.card : ℝ)) = x} 0 ∧
    HasSpeed S v

/-- The expected distance divided by time converges, also for periodic walks. -/
theorem limit_exists (A : Finset G) (h : A.Nonempty) :
    ∃ v ∈ Set.Icc (0:ℝ) 1, HasSpeed A v := by
  sorry

/-- Both coordinates refer to one marking of degree d. -/
theorem joint_iff (c v : ℝ) :
    (∃ d : ℕ, 2 ≤ d ∧ PairAt d c v) ↔
      (c = 0 ∧ v = 0) ∨ (0 ≤ c ∧ c < 1 ∧ 0 < v ∧ v < 1) := by
  sorry

/-- The degree threshold is uniform on the whole compact set. -/
theorem joint_compact {K : Set (ℝ × ℝ)} (k : IsCompact K)
    (sub : K ⊆ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ z ∈ K, PairAt d z.1 z.2 := by
  sorry

/-- Zero expansion and derived length at most five. -/
theorem vertical_iff (v : ℝ) :
    (∃ d : ℕ, 2 ≤ d ∧ SolvableAt d v) ↔ 0 ≤ v ∧ v < 1 := by
  sorry

theorem vertical_compact {a b : ℝ} (p : 0 < a) (q : b < 1) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ v ∈ Set.Icc a b, SolvableAt d v := by
  sorry

/-- A nondegenerate interval at one fixed degree, without a solvability condition. -/
theorem degree_237 : ∃ a b : ℝ, a < b ∧ ∀ v ∈ Set.Icc a b,
    ∃ (H : Type) (_ : Group H) (S : Finset H), GoodMark S ∧ S.card = 237 ∧ HasSpeed S v := by
  sorry

theorem quotient_speed :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (A : Finset G) (q : G →* H),
      Group.IsFinitelyPresented G ∧ Group.IsFinitelyPresented H ∧
      GoodMark A ∧ A.card = 20 ∧ GoodMark (A.image q) ∧ (A.image q).card = 20 ∧
      Function.Surjective q ∧ Set.InjOn q A ∧ Nonempty (q.ker ≃* FreeGroup (Fin 6)) ∧
      HasSpeed A (1/2) ∧ HasSpeed (A.image q) (1/2) := by
  sorry

end Speed
end Cheeger
