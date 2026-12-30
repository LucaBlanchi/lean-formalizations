module

public import Proofs.Single.Orthogonal

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Pow

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical Module Covers Finset
variable {R : Type} [CommRing R]

@[ext] structure Heis (R : Type) where
  x : R
  y : R
  z : R

namespace Heis

instance : One (Heis R) := ⟨⟨0,0,0⟩⟩
instance : Mul (Heis R) := ⟨fun a b => ⟨a.x+b.x,a.y+b.y,a.z+b.z+a.x*b.y⟩⟩
instance : Inv (Heis R) := ⟨fun a => ⟨-a.x,-a.y,a.x*a.y-a.z⟩⟩

@[simp] theorem x_one : (1 : Heis R).x = 0 := rfl
@[simp] theorem y_one : (1 : Heis R).y = 0 := rfl
@[simp] theorem z_one : (1 : Heis R).z = 0 := rfl
@[simp] theorem x_mul (a b : Heis R) : (a*b).x = a.x+b.x := rfl
@[simp] theorem y_mul (a b : Heis R) : (a*b).y = a.y+b.y := rfl
@[simp] theorem z_mul (a b : Heis R) : (a*b).z = a.z+b.z+a.x*b.y := rfl
@[simp] theorem x_inv (a : Heis R) : (a⁻¹).x = -a.x := rfl
@[simp] theorem y_inv (a : Heis R) : (a⁻¹).y = -a.y := rfl
@[simp] theorem z_inv (a : Heis R) : (a⁻¹).z = a.x*a.y-a.z := rfl

instance : Group (Heis R) :=
  Group.ofRightAxioms (by intros; ext <;> simp <;> ring)
    (by intro; ext <;> simp) (by intro; ext <;> simp)

def coords (R : Type) : Heis R ≃ R × R × R where
  toFun g := (g.x,g.y,g.z)
  invFun u := ⟨u.1,u.2.1,u.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {R : Type} [Fintype R] : Fintype (Heis R) := Fintype.ofEquiv _ (coords R).symm

theorem size (R : Type) : Nat.card (Heis R) = Nat.card R ^ 3 := by
  rw [Nat.card_congr (coords R),Nat.card_prod,Nat.card_prod]; ring

def X (a : R) : Heis R := ⟨a,0,0⟩

@[simp] theorem inv_xx (a b : R) : (X a)⁻¹ * X b = X (b-a) := by
  ext <;> simp [X]; ring

end Heis

theorem index_eq {Q Y : Type} [Group Q] (H : Subgroup Q) (f : Q → Y)
    (hs : Function.Surjective f) (he : ∀ a b, a⁻¹*b ∈ H ↔ f a = f b) :
    H.index = Nat.card Y := by
  choose g hg using hs
  let L : Y → Q ⧸ H := fun y => g y
  have hi : Function.Injective L := by
    intro x y h
    simpa [hg] using (he _ _).mp (QuotientGroup.eq.mp h)
  have ho : Function.Surjective L := by
    intro x
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨f a,QuotientGroup.eq.mpr ((he _ _).mpr (hg _))⟩
  rw [Subgroup.index_eq_card,Nat.card_congr (Equiv.ofBijective L ⟨hi,ho⟩).symm]

end PadicBetti.Single
