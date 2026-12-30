module

public import Proofs.CoRight

@[expose] public noncomputable section

namespace TwoProfiles.Tests.Act
open Classical Finset
variable {Q T G : Type} [Group Q] [Group T] [Group G]

variable {A B C E : Act Q}

def Equivalent (A B : Act Q) := ∃ e : A ≃* B, A.Respects B e

lemma Equivalent.refl (A : Act Q) : A.Equivalent A := ⟨MulEquiv.refl _,fun _ _ => rfl⟩
lemma Equivalent.symm (h : A.Equivalent B) : B.Equivalent A := by
  obtain ⟨e,he⟩ := h
  exact ⟨e.symm,he.symm⟩

lemma Equivalent.trans (h : A.Equivalent B) (h' : B.Equivalent C) : A.Equivalent C := by
  obtain ⟨e,he⟩ := h
  obtain ⟨d,hd⟩ := h'
  exact ⟨e.trans d,hd.comp he⟩

abbrev Hom (A B : Act Q) := {u : A →* B // A.Respects B u}

abbrev KHom (B : Act Q) (N : Subgroup A) := {u : Hom A B // N ≤ u.val.ker}

lemma khom_positive (C : Act Q) (N : Subgroup A) : 0 < Nat.card (KHom C N) :=
  Nat.card_pos_iff.mpr ⟨⟨⟨⟨1,fun q _ => (map_one (C.ρ q)).symm⟩,fun _ _ => rfl⟩⟩,inferInstance⟩

lemma khom_prod (B C : Act Q) (N : Subgroup A) :
    Nat.card (KHom (product B C) N) = Nat.card (KHom B N) * Nat.card (KHom C N) := by
  rw [← Nat.card_prod]
  apply Nat.card_congr
  exact {
    toFun f :=
      (⟨⟨(MonoidHom.fst _ _).comp f.val.val,fun q x => congrArg Prod.fst (f.val.property q x)⟩,
        fun x hx => congrArg Prod.fst (show f.val.val x = 1 from f.property hx)⟩,
       ⟨⟨(MonoidHom.snd _ _).comp f.val.val,fun q x => congrArg Prod.snd (f.val.property q x)⟩,
        fun x hx => congrArg Prod.snd (show f.val.val x = 1 from f.property hx)⟩)
    invFun z := ⟨⟨z.1.val.val.prod z.2.val.val,
      fun q x => Prod.ext (z.1.val.property q x) (z.2.val.property q x)⟩,
      fun _ h => Prod.ext (z.1.property h) (z.2.property h)⟩
    left_inv _ := rfl
    right_inv _ := rfl }

def post {e : B ≃* C} (he : B.Respects C e) (N : Subgroup A) (f : KHom B N) : KHom C N :=
  ⟨⟨e.toMonoidHom.comp f.val.val,he.comp f.val.property⟩,fun x h => by
    change e (f.val.val x) = 1
    rw [show f.val.val x = 1 from f.property h,map_one]⟩

lemma Equivalent.khom (h : B.Equivalent C) (N : Subgroup A) :
    Nat.card (KHom B N) = Nat.card (KHom C N) := by
  obtain ⟨e,he⟩ := h
  exact Nat.card_congr {
    toFun := post he N
    invFun := post he.symm N
    left_inv f := Subtype.ext (Subtype.ext (MonoidHom.ext fun _ => e.symm_apply_apply _))
    right_inv f := Subtype.ext (Subtype.ext (MonoidHom.ext fun _ => e.apply_symm_apply _)) }

theorem cancel (h : (product A C).Equivalent (product B E)) (hc : C.Equivalent E) :
    A.Equivalent B := by
  have he (N : Subgroup A) : Nat.card (KHom A N) = Nat.card (KHom B N) := by
    have e := h.khom N
    rw [khom_prod,khom_prod,hc.khom N] at e
    exact Nat.eq_of_mul_eq_mul_right (khom_positive E N) e
  let _ := Fintype.ofFinite (Subgroup A)
  let f : Hom A A := ⟨MonoidHom.id _,fun _ _ => rfl⟩
  let k := OrderDual (Subgroup A)
  let _ := Fintype.ofFinite k
  let F (B : Act Q) (u : Hom A B) : k := OrderDual.toDual u.val.ker
  have e := exact_counts (F A) (F B) (fun N => he N.ofDual) (F A f)
  have hp : 0 < Nat.card {u // F A u = F A f} :=
    Nat.card_pos_iff.mpr ⟨⟨⟨f,rfl⟩⟩,inferInstance⟩
  rw [e] at hp
  obtain ⟨u,hu⟩ := (Nat.card_pos_iff.mp hp).1
  have hi := (MonoidHom.ker_eq_bot_iff u.val).mp
    ((show u.val.ker = f.val.ker from hu).trans ((MonoidHom.id A).ker_eq_bot Function.injective_id))
  have card : Nat.card A = Nat.card B := by
    have h' : Nat.card (A × C) = Nat.card (B × E) := Nat.card_congr h.choose.toEquiv
    rw [Nat.card_prod,Nat.card_prod,Nat.card_congr hc.choose.toEquiv] at h'
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h'
  exact ⟨MulEquiv.ofBijective u.val ((Nat.bijective_iff_injective_and_card _).mpr ⟨hi,card⟩),
    u.property⟩

end TwoProfiles.Tests.Act
