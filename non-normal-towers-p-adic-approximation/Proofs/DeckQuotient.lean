module

public import Proofs.Transfer
public import Proofs.Torsion

/-! A finite quotient need not be a p-group. The image of H always is. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Module Set

variable {U Q A B R : Type} [Group U] [Group Q] [CommRing R] [AddCommGroup A] [AddCommGroup B]
  [Module R A] [Module R B] {D : ℕ → Subgroup U} {p : ℕ} {H : Subgroup U}
  {π : U →* Q}

lemma Filtration.image_unit [Fact p.Prime] [Finite Q] (f : Filtration p D)
    (through : ∃ t, D t ≤ π.ker) (H : Subgroup U) (hp : IsUnit (p:R)) :
    IsUnit (Nat.card (H.map π) : R) := by
  obtain ⟨t,level⟩ := through
  have pg : IsPGroup p (H.map π) := by
    rintro ⟨_,x,_,rfl⟩
    refine ⟨t,Subtype.ext ?_⟩
    rw [Subgroup.coe_pow]
    change π x ^ p^t = 1
    rw [←map_pow]
    exact level (by
      suffices ∀ i : ℕ, x^(p^i) ∈ D i from this t
      intro i
      induction i with
      | zero => rw [f.start]; trivial
      | succ i ih => rw [pow_succ,pow_mul]; exact f.step _ _ ih)
  obtain ⟨n,e⟩ := IsPGroup.iff_card.mp pg
  rw [e,Nat.cast_pow]
  exact hp.pow _

lemma linFixed_image (ρ : Q →* Module.End R B) :
    linFixed ρ (H.map π) = linFixed (ρ.comp π) H := by
  ext z
  constructor
  · intro h g hg
    exact h _ ⟨g,hg,rfl⟩
  · rintro h _ ⟨g,hg,rfl⟩
    exact h g hg

def awayAction (p : ℕ) (ρ : Q →* Module.End R B) : Motion Q (Away p B) where
  toFun g :=
    { toFun := fun x => ⟨ρ g x.val,by
        obtain ⟨m,hm,h⟩ := x.property
        exact ⟨m,hm,by rw [←map_nsmul,h,map_zero]⟩⟩
      invFun := fun x => ⟨ρ g⁻¹ x.val,by
        obtain ⟨m,hm,h⟩ := x.property
        exact ⟨m,hm,by rw [←map_nsmul,h,map_zero]⟩⟩
      left_inv := fun z => Subtype.ext (show ρ g⁻¹ (ρ g z.val) = z.val by
        rw [←Module.End.mul_apply,←map_mul,inv_mul_cancel,map_one]; rfl)
      right_inv := fun z => Subtype.ext (show ρ g (ρ g⁻¹ z.val) = z.val by
        rw [←Module.End.mul_apply,←map_mul,mul_inv_cancel,map_one]; rfl) }
  map_one' := by ext z; apply Subtype.ext; change ρ 1 z.val = z.val; rw [map_one]; rfl
  map_mul' := by
    intro x y
    ext z; apply Subtype.ext
    change ρ (x*y) z.val = ρ x (ρ y z.val)
    rw [map_mul]; rfl

def fixedAway (p : ℕ) (ρ : Q →* Module.End R B) (π : U →* Q) (H : Subgroup U) :
    Away p (linFixed ρ (H.map π)) ≃ fixed ((awayAction p ρ).comp π) H where
  toFun z := ⟨⟨z.val.val,by
      obtain ⟨m,hm,h⟩ := z.property
      exact ⟨m,hm,congrArg Subtype.val h⟩⟩,fun g hg => Subtype.ext (z.val.property _ ⟨g,hg,rfl⟩)⟩
  invFun z := ⟨⟨z.val.val,by
      rintro _ ⟨g,hg,rfl⟩
      exact congrArg Subtype.val (z.property g hg)⟩,by
      obtain ⟨m,hm,h⟩ := z.val.property
      exact ⟨m,hm,Subtype.ext h⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

end NonNormalTower
