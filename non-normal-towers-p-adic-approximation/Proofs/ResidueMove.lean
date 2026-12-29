module

public import Proofs.InvariantLattice

/-! Reduction of the permutation action. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Module

variable {Q V : Type} [Group Q] [AddCommGroup V] [Module ℚ V]
  {ρ : Q →* Module.End ℚ V} {M : Submodule ℤ V} (stable : StableLattice ρ M)
  {A B : Type} [AddCommGroup A] [AddCommGroup B]

def red (q : ℕ) : A →+ residue A q :=
  QuotientAddGroup.mk' _

lemma red_onto (q : ℕ) : Function.Surjective (red (A:=A) q) :=
  QuotientAddGroup.mk'_surjective _

lemma red_zero (q : ℕ) (x : A) : red q x = 0 ↔ ∃ y : A, q • y = x :=
  QuotientAddGroup.eq_zero_iff x

lemma red_scale (q : ℕ) (z : residue A q) : q • z = 0 := by
  obtain ⟨x,rfl⟩ := red_onto _ z
  rw [←map_nsmul,red_zero]; exact ⟨x,rfl⟩

def resMap (q : ℕ) (f : A →+ B) : residue A q →+ residue B q :=
  QuotientAddGroup.map _ _ f (by
    rintro _ ⟨x,rfl⟩
    exact ⟨f x,(map_nsmul f q x).symm⟩)

@[simp] lemma res_red (q : ℕ) (f : A →+ B) (x : A) :
    resMap q f (red q x) = red q (f x) := rfl

def integralMove (g : Q) : M →+ M where
  toFun x := ⟨ρ g x,stable g x x.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

lemma int_mul (g h : Q) (x : M) :
    integralMove stable (g*h) x = integralMove stable g (integralMove stable h x) :=
  Subtype.ext (show ρ (g*h) x = ρ g (ρ h x) by rw [map_mul]; rfl)

lemma int_one (x : M) : integralMove stable 1 x = x :=
  Subtype.ext (show ρ 1 x = x by rw [map_one]; rfl)

def residueMove (q : ℕ) : Motion Q (residue M q) where
  toFun g :=
    { toFun := resMap q (integralMove stable g)
      invFun := resMap q (integralMove stable g⁻¹)
      left_inv := by
        intro z
        obtain ⟨x,rfl⟩ := red_onto _ z
        simp only [res_red,←int_mul,inv_mul_cancel,int_one]
      right_inv := by
        intro z
        obtain ⟨x,rfl⟩ := red_onto _ z
        simp only [res_red,←int_mul,mul_inv_cancel,int_one] }
  map_one' := by
    ext z
    obtain ⟨x,rfl⟩ := red_onto _ z
    change red q (integralMove stable 1 x) = red q x
    rw [int_one]
  map_mul' := by
    intro g h
    ext z
    obtain ⟨x,rfl⟩ := red_onto _ z
    change red q (integralMove stable (g*h) x) =
      red q (integralMove stable g (integralMove stable h x))
    rw [int_mul]

lemma move_red (q : ℕ) (g : Q) (x : M) :
    residueMove stable q g (red q x) = red q (integralMove stable g x) := rfl

end NonNormalTower
