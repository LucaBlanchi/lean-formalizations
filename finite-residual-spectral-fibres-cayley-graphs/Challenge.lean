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

local notation "F₂" => FreeGroup Bool

/-- The positive part of Theorem A. Marked groups are given by characteristic
functions of normal subgroups of the free group. We allow all even moduli,
including zero (the infinite cyclic case), and arbitrary abelian factors. -/
theorem shift_classification :
    ∃ (N : Subgroup F₂) (_ : N.Normal),
      Group.ResiduallyFinite (F₂ ⧸ N) ∧ derivedSeries (F₂ ⧸ N) 3 = ⊥ ∧
      ∀ n : ℕ, 2 ∣ n →
        ∃ (R : (F₂ → Bool) → Subgroup F₂) (_ : ∀ r, (R r).Normal)
          (χ : (F₂ → Bool) → F₂ → Bool),
          Continuous χ ∧ Function.Injective χ ∧ (∀ r w, χ r w = true ↔ w ∈ R r) ∧
          (∀ r, Subgroup.center (F₂ ⧸ R r) = derivedSeries (F₂ ⧸ R r) 2 ∧
            Nonempty (derivedSeries (F₂ ⧸ R r) 2 ≃* Multiplicative (ZMod n)) ∧
            (∀ x, x ∈ derivedSeries (F₂ ⧸ R r) 2 ↔
              ∀ (H : Type) [Group H] [Finite H] (m : (F₂ ⧸ R r) →* H), m x = 1) ∧
            (n = 0 → Bi (F₂ ⧸ R r)) ∧
            (∃ t : (F₂ ⧸ R r) →* (F₂ ⧸ derivedSeries F₂ 2),
              t.ker = derivedSeries (F₂ ⧸ R r) 2 ∧
              ∀ w, t (QuotientGroup.mk' (R r) w) = QuotientGroup.mk' (derivedSeries F₂ 2) w) ∧
            (∃ t : (F₂ ⧸ N) →* (F₂ ⧸ R r), t.ker ≤ Subgroup.center (F₂ ⧸ N) ∧
              ∀ w, t (QuotientGroup.mk' N w) = QuotientGroup.mk' (R r) w)) ∧
          ∀ r s, (Nonempty ((F₂ ⧸ R r) ≃* (F₂ ⧸ R s)) ↔ ∃ x, ∀ w, r w = s (x*w)) ∧
            (Related (F₂ ⧸ R r) (F₂ ⧸ R s) ↔ ∃ x, ∀ w, r w = s (x*w)) ∧
            ∀ (H T : Type) [CommGroup H] [CommGroup T],
              Related ((F₂ ⧸ R r) × H) ((F₂ ⧸ R s) × T) → ∃ x, ∀ w, r w = s (x*w) := by
  sorry

end FiniteResidual
