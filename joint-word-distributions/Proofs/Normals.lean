module
public import Proofs.Necessary

@[expose] public section
noncomputable section
namespace WordTests
open Function Finset
open scoped Classical
variable {G H : Type} [Group G] [Group H]

abbrev Normal (G : Type) [Group G] := {N : Subgroup G // N.Normal}

instance isNormal (N : Normal G) : N.val.Normal := N.property

instance : OrderBot (Normal G) where
  bot := ⟨⊥,inferInstance⟩
  bot_le _ := (bot_le : (⊥ : Subgroup G) ≤ _)

instance : SemilatticeSup (Normal G) where
  sup K L := ⟨K.val ⊔ L.val,inferInstance⟩
  le_sup_left := fun _ _ => (le_sup_left : (_ : Subgroup G) ≤ _)
  le_sup_right := fun _ _ => (le_sup_right : (_ : Subgroup G) ≤ _)
  sup_le := fun _ _ _ a b => sup_le (show (_ : Subgroup G) ≤ _ from a)
    (show (_ : Subgroup G) ≤ _ from b)

@[simp] theorem sup_val (A B : Normal G) : (A ⊔ B).val = A.val ⊔ B.val := rfl
@[simp] theorem bot_val : (⊥ : Normal G).val = ⊥ := rfl

abbrev Factor (N : Normal G) := G ⧸ N.val

def down (N : Normal G) : G →* Factor N := QuotientGroup.mk' N.val

theorem down_onto (N : Normal G) : Surjective (down N) := QuotientGroup.mk'_surjective _

@[simp] theorem down_ker (N : Normal G) : (down N).ker = N.val := QuotientGroup.ker_mk' _

theorem down_one (N : Normal G) (x : G) : down N x = 1 ↔ x ∈ N.val :=
  QuotientGroup.eq_one_iff _

def pre (p : G →* H) (N : Normal H) : Normal G :=
  ⟨N.val.comap p,N.property.comap p⟩

def post (p : G →* H) (hp : Surjective p) (N : Normal G) : Normal H :=
  ⟨N.val.map p,N.property.map p hp⟩

theorem pre_post (p : G →* H) (hp : Surjective p) (N : Normal G) :
    (pre p (post p hp N)).val = N.val ⊔ p.ker :=
  Subgroup.comap_map_eq p N.val

theorem post_pre (p : G →* H) (hp : Surjective p) (N : Normal H) :
    post p hp (pre p N) = N := by
  apply Subtype.ext; ext y
  change (∃ x, p x ∈ N.val ∧ p x = y) ↔ _
  constructor
  · rintro ⟨x,hx,rfl⟩; exact hx
  obtain ⟨x,rfl⟩ := hp y
  exact fun h => ⟨x,h,rfl⟩

def restrict (p : G →* H) (hp : Surjective p) (N : Normal G) :
    N.val →* (post p hp N).val :=
  (p.comp N.val.subtype).codRestrict _ (fun x => ⟨x,x.property,rfl⟩)

theorem restrict_onto (p : G →* H) (hp : Surjective p) (N : Normal G) :
    Surjective (restrict p hp N) := by
  rintro ⟨y,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

theorem pre_le (p : G →* H) {A B : Normal H} (h : A ≤ B) : pre p A ≤ pre p B :=
  fun _ hx => (show A.val ≤ B.val from h) hx

theorem above_ker (p : G →* H) (A : Normal H) : p.ker ≤ (pre p A).val := by
  intro x hx
  change p x ∈ A.val
  rw [show p x = 1 from hx]
  exact A.val.one_mem

end WordTests
