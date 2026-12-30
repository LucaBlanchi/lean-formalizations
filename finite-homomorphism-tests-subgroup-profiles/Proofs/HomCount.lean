module

public import Proofs.Fibres

@[expose] public noncomputable section

namespace TwoProfiles.Tests
open Classical

variable {G H : Type} [Group G] [Group H]

def hL (G T : Type) [Group G] [Group T] := Nat.card (T →* G)
def hR (G T : Type) [Group G] [Group T] := Nat.card (G →* T)

def Determines (h : (G T : Type) → [Group G] → [Group T] → ℕ) :=
  ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
  (∀ (T : Type) [Group T] [Finite T], h G T = h H T) → Nonempty (G ≃* H)

scoped instance [Finite G] [Finite H] : Finite (G →* H) :=
  .of_injective _ DFunLike.coe_injective
scoped instance [Finite G] : Finite (Subgroup G) := .of_injective _ SetLike.coe_injective

section
variable (G) {T : Type} [Group T]

def kerIx (f : T →* G) : OrderDual {N : Subgroup T // N.Normal} :=
  OrderDual.toDual ⟨f.ker,inferInstance⟩

lemma left_sub (N : Subgroup T) [N.Normal] :
    Nat.card {f : T →* G // N ≤ f.ker} = hL G (T ⧸ N) := by
  apply Nat.card_congr
  exact {
    toFun f := QuotientGroup.lift N f.1 f.2
    invFun g := ⟨g.comp (QuotientGroup.mk' N), fun x hx => by
      change g (QuotientGroup.mk x) = 1
      rw [(QuotientGroup.eq_one_iff x).mpr hx, map_one]⟩
    left_inv f := by ext; rfl
    right_inv g := by
      apply MonoidHom.ext
      intro y
      obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
      rfl }

lemma right_sub (B : Subgroup T) :
    Nat.card {f : G →* T // f.range ≤ B} = hR G B := by
  apply Nat.card_congr
  exact {
    toFun f := f.val.codRestrict B (fun x => f.2 ⟨x,rfl⟩)
    invFun g := ⟨B.subtype.comp g, by rintro x ⟨y,rfl⟩; exact (g y).property⟩
    left_inv f := by ext; rfl
    right_inv g := by ext; rfl }
end

variable [Finite G] [Finite H]
lemma injection (h : ∀ (T : Type) [Group T] [Finite T], hL G T = hL H T) :
    ∃ f : G →* H, Function.Injective f := by
  let K := OrderDual {N : Subgroup G // N.Normal}
  let _ := Fintype.ofFinite K
  let z : K := kerIx G (MonoidHom.id G)
  have e := exact_counts (kerIx G (T := G)) (kerIx H) (fun N => by
    let _ := N.ofDual.property
    exact (left_sub G N.ofDual.val).trans ((h _).trans (left_sub H N.ofDual.val).symm)) z
  have p : 0 < Nat.card {x : G →* G // kerIx G x = z} :=
    Nat.card_pos_iff.mpr ⟨⟨⟨MonoidHom.id G,rfl⟩⟩,inferInstance⟩
  rw [e] at p
  obtain ⟨f,hf⟩ := (Nat.card_pos_iff.mp p).1
  exact ⟨f,(MonoidHom.ker_eq_bot_iff f).mp
    ((congrArg (fun N : K => N.ofDual.val) hf).trans
      ((MonoidHom.id G).ker_eq_bot Function.injective_id))⟩

lemma surjection (h : ∀ (T : Type) [Group T] [Finite T], hR G T = hR H T) :
    ∃ f : G →* H, Function.Surjective f := by
  let _ := Fintype.ofFinite (Subgroup H)
  have e := exact_counts (fun f : G →* H => f.range) (fun f : H →* H => f.range)
    (fun B => (right_sub G B).trans ((h _).trans (right_sub H B).symm)) ⊤
  have p : 0 < Nat.card {f : H →* H // f.range = ⊤} :=
    Nat.card_pos_iff.mpr ⟨⟨⟨MonoidHom.id H,MonoidHom.range_eq_top.mpr Function.surjective_id⟩⟩,
      inferInstance⟩
  rw [← e] at p
  obtain ⟨f,hf⟩ := (Nat.card_pos_iff.mp p).1
  exact ⟨f,MonoidHom.range_eq_top.mp hf⟩

theorem determines_left : Determines hL := by
  intro G H _ _ _ _ h
  obtain ⟨f,hf⟩ := injection h
  obtain ⟨g,hg⟩ := injection (G := H) (H := G) fun T _ _ => (h T).symm
  exact ⟨MulEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨hf,le_antisymm (Nat.card_le_card_of_injective _ hf) (Nat.card_le_card_of_injective _ hg)⟩)⟩

theorem determines_right : Determines hR := by
  intro G H _ _ _ _ h
  obtain ⟨f,hf⟩ := surjection h
  obtain ⟨g,hg⟩ := surjection (G := H) (H := G) fun T _ _ => (h T).symm
  exact ⟨MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card _).mpr
    ⟨hf,le_antisymm (Nat.card_le_card_of_surjective _ hg) (Nat.card_le_card_of_surjective _ hf)⟩)⟩

end TwoProfiles.Tests
