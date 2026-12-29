module
public import Proofs.Generation

@[expose] public section
noncomputable section
namespace DiagonalAmalgam
open Monoid Function
universe u

variable {E D J : Type u} [Group E] [Group D] [Group J]

theorem normal_double (h : (⊤ : Subgroup D).IsFinitelyNormallyGenerated) :
    (⊤ : Subgroup (DoubleFree D)).IsFinitelyNormallyGenerated := by
  obtain ⟨S,hS,he⟩ := h
  let T := in₁ '' S ∪ in₂ '' S
  refine ⟨T, (hS.image _).union (hS.image _),?_⟩
  let N := Subgroup.normalClosure T
  let q := QuotientGroup.mk' N
  have kill (f : D →* DoubleFree D) (hf : f '' S ⊆ T) : q.comp f = 1 := by
    have le : Subgroup.normalClosure S ≤ (q.comp f).ker := by
      apply Subgroup.normalClosure_le_normal
      intro x hx
      exact (QuotientGroup.eq_one_iff (N := N) (f x)).mpr
        (Subgroup.subset_normalClosure (hf ⟨x,hx,rfl⟩))
    rw [he] at le
    exact MonoidHom.ext (fun x => le (Subgroup.mem_top x))
  have hq : q = 1 := by
    apply PushoutI.hom_ext_nonempty
    rintro (_|_)
    · exact kill in₁ Set.subset_union_left
    · exact kill in₂ Set.subset_union_right
  exact top_unique fun x _ => (QuotientGroup.eq_one_iff (N := N) x).mp
    (show q x = 1 by rw [hq]; rfl)

theorem stage_one (i : E →* D) (j : DoubleFree D →* J)
    (hi : Injective i) (hi' : Preserves i) (hj : Injective j) (lift : Lifts E)
    (normal : (⊤ : Subgroup D).IsFinitelyNormallyGenerated) [Group.FG J]
    (free : CH (unitMap (D := D)) (unitMap (D := D)))
    (adj : CH j (cover (MonoidHom.id (DoubleFree D)) surjective_id).edge) :
    ∃ (K : Type u) (_ : Group K), Group.FG K ∧ ∃ k : E →* K, Injective k ∧ Preserves k := by
  exact ⟨Presented (MonoidHom.id _) surjective_id j,inferInstance,
    finite_generation _ _ _ (normal_double normal),
    diagonal_extension i j _ hi hi' hj lift free adj⟩

theorem stage_two {F : Type u} [Group F] [Group.IsFinitelyPresented F]
    [Group.IsFinitelyPresented J] {S : Set F} (gen : Subgroup.closure S = ⊤) (hs : S.Finite)
    (i : E →* D) (j : DoubleFree D →* J) (p : F →* DoubleFree D) (hp : Surjective p)
    (hi : Injective i) (hi' : Preserves i) (hj : Injective j) (lift : Lifts E)
    (free : CH (unitMap (D := D)) (unitMap (D := D)))
    (adj : CH j (cover p hp).edge) :
    Group.IsFinitelyPresented (Presented p hp j) ∧
      ∃ k : E →* Presented p hp j, Injective k ∧ Preserves k :=
  ⟨finite_presentation p hp j gen hs, diagonal_extension i j _ hi hi' hj lift free adj⟩

end DiagonalAmalgam
