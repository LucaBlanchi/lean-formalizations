module
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Order.Zorn
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

@[expose] public section
noncomputable section
namespace FiniteResidual
open ProfiniteGrp.ProfiniteCompletion

def Bi (G : Type) [Group G] :=
  ∃ lt : G → G → Prop, (∀ x, ¬ lt x x) ∧
    (∀ x y z, lt x y → lt y z → lt x z) ∧
    (∀ x y, x ≠ y → lt x y ∨ lt y x) ∧
    (∀ a x y, lt x y → lt (a*x) (a*y) ∧ lt (x*a) (y*a))

def Related (G H : Type) [Group G] [Group H] :=
  ∃ (L : Subgroup G) (K : Subgroup H), L.FiniteIndex ∧ K.FiniteIndex ∧ Nonempty (L ≃* K)

/-- A continuum of pairwise noncommensurable two-generator residually finite
groups of derived length exactly three, with a common profinite completion.
All are bi-orderable central extensions of the rank-two free metabelian group. -/
theorem nikolovSegal :
    ∃ (G : (ℕ → Bool) → Type) (_ : ∀ r, Group (G r)),
      (∀ r, Group.ResiduallyFinite (G r) ∧
        (∃ x y : G r, Subgroup.closure ({x,y} : Set (G r)) = ⊤) ∧
        derivedSeries (G r) 3 = ⊥ ∧ derivedSeries (G r) 2 ≠ ⊥ ∧ Bi (G r) ∧
        ∃ f : G r →* (FreeGroup Bool ⧸ derivedSeries (FreeGroup Bool) 2),
          Function.Surjective f ∧ f.ker ≤ Subgroup.center (G r)) ∧
      (∀ r s, Nonempty (completion (GrpCat.of (G r)) ≃ₜ* completion (GrpCat.of (G s)))) ∧
      (∀ r s, r ≠ s → ¬ Related (G r) (G s)) := by
  sorry

end FiniteResidual
