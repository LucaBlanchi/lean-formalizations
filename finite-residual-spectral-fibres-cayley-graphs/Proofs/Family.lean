module
public import Proofs.Continuum
public import Proofs.Biorder
public import Proofs.Profinite
@[expose] public section
noncomputable section
namespace FiniteResidual

open ProfiniteGrp.ProfiniteCompletion

/-- Both assertions of Corollary 6.2. -/
theorem family :
    ∃ (G : (ℕ → Bool) → Type) (_ : ∀ r, Group (G r)),
      (∀ r, Group.ResiduallyFinite (G r) ∧
        (∃ x y : G r, Subgroup.closure ({x,y} : Set (G r)) = ⊤) ∧
        derivedSeries (G r) 3 = ⊥ ∧ derivedSeries (G r) 2 ≠ ⊥ ∧ Bi (G r) ∧
        ∃ f : G r →* (FreeGroup Bool ⧸ derivedSeries (FreeGroup Bool) 2),
          Function.Surjective f ∧ f.ker ≤ Subgroup.center (G r)) ∧
      (∀ r s, Nonempty (completion (GrpCat.of (G r)) ≃ₜ* completion (GrpCat.of (G s)))) ∧
      (∀ r s, r ≠ s → ¬ Related (G r) (G s)) := by
  obtain ⟨t,ht⟩ := select
  exact ⟨fun r => Model (t r),fun _ => inferInstance,
    fun r => ⟨finite_separation _,⟨_,_,two_marks _⟩,three _,Detector.nonzero _,
      bi_model _,central_model _⟩,
    fun _ _ => common _ _,ht⟩
end FiniteResidual
