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
  obtain ⟨u,hu⟩ := Shift.painting
  refine ⟨Shift.shared,inferInstance,Shift.common_rf,?_,?_⟩
  · apply eq_bot_iff.mpr
    apply Subgroup.commutator_le.mpr
    intro x hx y _
    rw [Subgroup.mem_bot,commutatorElement_eq_one_iff_mul_comm]
    exact ((Subgroup.mem_center_iff.mp (Shift.common_central hx)) y).symm
  intro n hn
  refine ⟨fun r => Shift.K (Shift.paint u r) n,fun r => inferInstance,
    Shift.code u n,Shift.continuous_code u n,Shift.injective_code u n hn,Shift.read_code u n,?_,?_⟩
  · intro r
    exact ⟨Shift.centre_eq _ _,Shift.cyclic _ _ hu (Shift.painted u r),
      Shift.residual _ _ hu (Shift.painted u r),by rintro rfl; exact Shift.bi_model _,
      Shift.standard_quotient _ _,Shift.above _ _⟩
  intro r s
  have he := Shift.both u hu hn r s
  exact ⟨he.1,he.2,fun _ _ _ _ h => Shift.converse u hn hu h⟩

end FiniteResidual
