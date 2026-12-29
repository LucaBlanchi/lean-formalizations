module

public import Proofs.Diagonalization
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.SetTheory.Cardinal.Free

@[expose] public section

namespace ZeroSeminorm.Obstruction

open Digits
open scoped Classical
noncomputable section

variable {E K J L : Type} [Group E] [Group K] [Group J] [Group L]

theorem pull_inverse (u : K →* J) (e : J ≃* L) (X : EH (Bar.bd J 2)) :
    pull (e.toMonoidHom.comp u) (pull e.symm.toMonoidHom X) = pull u X := by
  obtain ⟨x,rfl⟩ := (Boundaries (Bar.bd J 2)).mkQ_surjective X
  apply congrArg (Boundaries (Bar.bd K 2)).mkQ
  apply Subtype.ext
  apply Bar.gen_ext
  intro t
  change x.val (Bar.induced e.symm.toMonoidHom 3
    (Bar.induced (e.toMonoidHom.comp u) 3 (Bar.gen t))) =
    x.val (Bar.induced u 3 (Bar.gen t))
  rw [Bar.induced_gen,Bar.induced_gen,Bar.induced_gen]
  congr 2
  funext i
  exact e.symm_apply_apply _

abbrev Code := Σ n : ℕ, {s : Set (FreeGroup (Fin n)) // s.Finite}

abbrev target (d : Code) := PresentedGroup d.2.val

theorem represented (J : Type) [Group J] [Group.IsFinitelyPresented J] :
    ∃ d : Code, Nonempty (J ≃* target d) := by
  obtain ⟨n,R,hR,h⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G:=J)
  exact ⟨⟨n,R,hR⟩,h⟩

theorem countable_target (d : Code) : Countable (target d) :=
  (QuotientGroup.mk'_surjective (Subgroup.normalClosure d.2.val)).countable

/-- Diagonal degree-three obstruction for a two-generated group, conditional
on the geometric filling input. No effectivity assertion on the source. -/
theorem obstruction [Countable E] (hc : Costly E) :
    ∃ K : Type, ∃ _ : Group K, (∃ π : FTwo →* K, Function.Surjective π) ∧
      ∃ T : Seq →ₗᵢ[ℝ] EH (Bar.bd K 2), ∀ (a : Seq) (J : Type) [Group J]
        [Group.IsFinitelyPresented J] (u : K →* J) (X : EH (Bar.bd J 2)),
        ‖a‖ ≤ ‖T a - pull u X‖ := by
  let _ : ∀ n : ℕ, Countable {s : Set (FreeGroup (Fin n)) // s.Finite} := fun _ => Set.Countable.ofPred_finite.to_subtype
  let _ : Nonempty Code := ⟨0,∅,Set.finite_empty⟩
  let _ : ∀ t, Countable (target t) := countable_target
  obtain ⟨K,g,hK,T,hT⟩ := distance (J:=target) hc
  refine ⟨K,g,hK,T,?_⟩
  intro a J _ _ u X
  obtain ⟨d,⟨e⟩⟩ := represented J
  rw [← pull_inverse u e X]
  exact hT _ d _ _

end
end ZeroSeminorm.Obstruction
