module

public import Proofs.TwistChoice
public import Mathlib.Algebra.Category.Grp.EnoughInjectives

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
variable {G D E M N : Type} [Group G] [Group D] [Group E]
  [AddCommGroup M] [AddCommGroup N] {ρ : Act G M} {σ : Act G N}
  {p : G →* D} {q : G →* E} {u : E →* D} {F H : Mix D G M} {n : ℕ}

abbrev DoubleDual (M : Type) [AddCommGroup M] := (M →+ ℚ) →+ ℚ

def evDual (M : Type) [AddCommGroup M] : M →+ DoubleDual M where
  toFun x := AddMonoidHom.mk' (fun f => f x) (fun _ _ => rfl)
  map_zero' := by ext f; exact map_zero f
  map_add' x y := by ext f; exact map_add f _ _

def both (f : M →+ N) : DoubleDual M →+ DoubleDual N where
  toFun b := AddMonoidHom.mk' (fun a => b (a.comp f)) (fun x y => map_add b (x.comp f) (y.comp f))
  map_zero' := rfl
  map_add' _ _ := rfl

def second (ρ : Act G M) : Act G (DoubleDual M) where
  toFun g := both (op ρ g)
  map_one' := by unfold op; rw [map_one]; rfl
  map_mul' x y := by rw [op_mul]; rfl

def dualMap (M : Type) [AddCommGroup M] :
    Module.End ℤ M →+ (DoubleDual M →+ DoubleDual M) :=
  AddMonoidHom.mk' (fun f => both f.toAddMonoidHom) (by
    intro f g
    ext x y
    change x (y.comp (f+g).toAddMonoidHom) = x (y.comp f.toAddMonoidHom) + x (y.comp g.toAddMonoidHom)
    rw [← map_add]
    apply congrArg x; ext a
    exact map_add y _ _)

instance divisible_dual : DivisibleBy (DoubleDual M) ℤ where
  div x n := (n:ℚ)⁻¹ • x
  div_zero := by intro x; simp
  div_cancel := by
    intro x n hn
    ext y
    simp [zsmul_eq_mul,Int.cast_ne_zero.mpr hn]

end ProfiniteFibres.Ordinary.Twisted
