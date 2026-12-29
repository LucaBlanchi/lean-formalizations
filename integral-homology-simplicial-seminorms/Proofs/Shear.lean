module

public import Proofs.FamilyLift
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.SetTheory.Cardinal.Free

@[expose] public section

namespace ZeroSeminorm.Shear

open Multiplicative
open scoped Classical commutatorElement

abbrev Base (D : Type) [Group D] := Monoid.Coprod D (FreeGroup D)

variable {D : Type} [Group D]

abbrev ground (D : Type) [Group D] : D →* Base D := Monoid.Coprod.inl
def letter (a : D) : Base D := Monoid.Coprod.inr (FreeGroup.of a)

def assign {L : Type} [Group L] (u : D →* L) (v : D → L) : Base D →* L :=
  Monoid.Coprod.lift u (FreeGroup.lift v)

@[simp] theorem ground_value {L : Type} [Group L] (u : D →* L) (v : D → L) (x : D) :
    assign u v (ground D x) = u x := rfl

@[simp] theorem letter_value {L : Type} [Group L] (u : D →* L) (v : D → L) (x : D) :
    assign u v (letter x) = v x := FreeGroup.lift_apply_of

theorem determined {L : Type} [Group L] {u v : Base D →* L}
    (hu : ∀ a, u (ground D a) = v (ground D a))
    (hv : ∀ a, u (letter a) = v (letter a)) : u = v :=
  Monoid.Coprod.hom_ext (MonoidHom.ext hu) (FreeGroup.ext_hom _ _ hv)

def stage (k : ℤ) : Base D →* Base D :=
  assign (ground D) fun x => (ground D x)^k * letter x

theorem stage_zero (x : Base D) : stage 0 x = x := by
  have he : stage 0 = MonoidHom.id (Base D) :=
    determined (fun _ => rfl) (fun _ => by simp [stage])
  rw [he];rfl

theorem stage_add (k l : ℤ) (x : Base D) : stage (k+l) x = stage k (stage l x) := by
  have he : stage (k+l) = (stage k).comp (stage l : Base D →* Base D) :=
    determined (fun _ => rfl) (fun _ => by simp [stage,add_comm k l,zpow_add,mul_assoc])
  rw [he];rfl

def action (D : Type) [Group D] : Multiplicative ℤ →* MulAut (Base D) where
  toFun k := {
    toFun := stage k.toAdd
    invFun := stage (-k.toAdd)
    map_mul' := map_mul _
    left_inv x := by simp only [← stage_add,neg_add_cancel,stage_zero]
    right_inv x := by simp only [← stage_add,add_neg_cancel,stage_zero]
  }
  map_one' := MulEquiv.ext stage_zero
  map_mul' k l := MulEquiv.ext (stage_add k.toAdd l.toAdd)

abbrev Over (D : Type) [Group D] := SemidirectProduct (Base D) (Multiplicative ℤ) (action D)

open SemidirectProduct

def into (D : Type) [Group D] : D →* Over D := inl.comp (ground D)

def step (D : Type) [Group D] : Over D := inr (ofAdd 1)

theorem realize (x : D) : ⁅step D,inl (letter x)⁆ = into D x := by
  rw [step,commutatorElement_def,← map_inv,← inl_aut,← map_inv,← map_mul]
  change inl (stage 1 (letter x) * (letter x)⁻¹) = inl (ground D x)
  rw [stage,letter_value,zpow_one,mul_inv_cancel_right]

def rho (k : ℤ) : Base D →* D := assign (MonoidHom.id D) fun x => x^k

theorem shear (k l : ℤ) (x : Base D) : rho k (stage l x) = rho (k+l) x := by
  have he : (rho k).comp (stage l : Base D →* Base D) = rho (k+l) :=
    determined (fun _ => rfl) (fun _ => by simp [rho,stage,add_comm k l,zpow_add])
  exact DFunLike.congr_fun he x

theorem countable_over (D : Type) [Group D] [Countable D] : Countable (Over D) := by
  let _ : Countable (Base D) := Monoid.Coprod.mk_surjective.countable
  exact Function.Injective.countable (f := fun x : Over D => (x.left,x.right.toAdd))
    fun _ _ h => SemidirectProduct.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

end ZeroSeminorm.Shear
