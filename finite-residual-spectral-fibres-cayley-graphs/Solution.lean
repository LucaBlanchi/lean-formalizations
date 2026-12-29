module
public import Proofs

@[expose] public section
noncomputable section
namespace FiniteResidual
open ProfiniteGrp.ProfiniteCompletion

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
  exact family

end FiniteResidual
