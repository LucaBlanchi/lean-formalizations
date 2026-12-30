module

public import Proofs.Radical

@[expose] public noncomputable section

namespace ProfiniteFibres

open SemidirectProduct

variable {W A : Type} [Group W] [CommGroup A] {α β : W →* MulAut A}
    {K : Subgroup (Ext α)} {L : Subgroup (Ext β)} [L.FiniteIndex]

def PreservesFibre (β : W →* MulAut A) :=
  ∀ {α : W →* MulAut A} {K : Subgroup (Ext α)} {L : Subgroup (Ext β)} [L.FiniteIndex]
    (e : K ≃* L) {x : K}, down K x = 1 → down L (e x) = 1

lemma preserved (h : TrivialRadical W) : PreservesFibre β :=
  @fun _ _ _ _ e _ hx => kills_fibre h e hx

variable (h : PreservesFibre β) (e : K ≃* L)

def inducedFun (e : K ≃* L) (a : A) : A := (e (up K a)).val.left

include h in
lemma induced_eq (a : A) : (e (up K a)).val = inl (inducedFun e a) :=
  fibre_identity (x:=(e (up K a)).val) (h e (down_up K a))

def induced (h : PreservesFibre β) (e : K ≃* L) : A →* A where
  toFun := inducedFun e
  map_one' := by simp [inducedFun]
  map_mul' := by
    intro a b
    apply inl_injective (φ:=β)
    rw [← induced_eq h, map_mul, map_mul,Subgroup.coe_mul,induced_eq h,induced_eq h,map_mul]

lemma induced_formula (a : A) : (e (up K a)).val = inl (induced h e a) := induced_eq h e a

lemma induced_acts (w : K) (a : A) :
    induced h e (α (down K w) a) = β (down L (e w)) (induced h e a) := by
  apply inl_injective (φ:=β)
  rw [← induced_formula,← conjugate_up,map_mul,map_mul,map_inv,
      Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,induced_formula,conjugate_inl]
  rfl

variable [K.FiniteIndex]

omit [K.FiniteIndex] in
lemma scaled (a : A) :
    up L (induced h e a) = e (up K a) ^ scale L := by
  apply Subtype.ext
  rw [up_val,Subgroup.coe_pow,induced_formula,map_pow]

lemma induced_inverse (h' : PreservesFibre α) (a : A) :
    induced h e (induced h' e.symm a) = (a ^ scale L) ^ scale K := by
  apply inl_injective (φ:=β)
  rw [← induced_formula,scaled,map_pow,MulEquiv.apply_symm_apply,Subgroup.coe_pow,up_val]; simp

lemma induced_injective [IsMulTorsionFree A] : Function.Injective (induced h e) := by
  intro a b he
  apply up_injective K
  apply e.injective
  apply Subtype.ext
  rw [induced_formula h,induced_formula h,he]

lemma induced_hits (h' : PreservesFibre α) (a : A) : ∃ b, induced h e b = (a ^ scale L) ^ scale K :=
  ⟨_,induced_inverse h e h' a⟩

end ProfiniteFibres
