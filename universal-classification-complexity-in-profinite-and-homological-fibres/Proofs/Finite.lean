module

public import Proofs.Recognition
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Perm

@[expose] public noncomputable section

namespace ProfiniteFibres

open Monoid

variable {B R Q A D : Type} [Group B] [Group R] [Group Q] [Group A] [Group D]

lemma finite_probes (A D : Type) [Group A] [Group D] [Group.FG A] [Finite D] :
    Finite (A →* D) := by
  obtain ⟨_,S,_,hS⟩ := Group.fg_iff'.mp (inferInstance : Group.FG A)
  refine Finite.of_injective (fun f : A →* D => fun s : S => f s.val) ?_
  intro f g h
  apply MonoidHom.eq_of_eqOn_dense hS
  intro x hx
  exact congrFun h ⟨x,hx⟩

def probeAction (ρ : R →* MulAut A) (D : Type) [Group D] :
    R →* Equiv.Perm (A →* D) where
  toFun r :=
    { toFun := fun f => f.comp (ρ r⁻¹).toMonoidHom
      invFun := fun f => f.comp (ρ r).toMonoidHom
      left_inv := by
        intro f; apply MonoidHom.ext; intro x; simp
      right_inv := by
        intro f; apply MonoidHom.ext; intro x; simp }
  map_one' := by
    apply Equiv.ext; intro f; apply MonoidHom.ext; intro x; simp
  map_mul' := by
    intro x y; apply Equiv.ext; intro f; apply MonoidHom.ext; intro z; simp

lemma action_match (ρ : R →* MulAut A) {r s : R}
    (h : probeAction ρ D r = probeAction ρ D s) (f : A →* D) (a : A) :
    f (ρ r a) = f (ρ s a) := by
  have he : probeAction ρ D r⁻¹ = probeAction ρ D s⁻¹ := by rw [map_inv,h,map_inv]
  have hh := DFunLike.congr_fun (Equiv.congr_fun he f) a
  simpa [probeAction] using hh

namespace Input

variable (I : Input B R Q) (ρ : Double R × Double R →* MulAut A)

def action (w : R) : Double B →* MulAut A := ρ.comp (I.pair w)
abbrev Extension (w : R) := SemidirectProduct A (Double B) (I.action ρ w)

lemma same_word {s t : R} (h : I.π s = I.π t) :
    Nonempty (I.Extension ρ s ≃* I.Extension ρ t) := by
  obtain ⟨v,hv⟩ := I.equal_match h
  refine ⟨SemidirectProduct.congr (MulEquiv.refl _) (twist v) ?_⟩
  intro b; simp only [action,MonoidHom.comp_apply,hv]; rfl

def change (s t : R) (v : B) : I.Extension ρ s ≃ I.Extension ρ t where
  toFun x := ⟨x.left,twist v x.right⟩
  invFun x := ⟨x.left,twist v⁻¹ x.right⟩
  left_inv x := congrArg (SemidirectProduct.mk x.left) (DFunLike.congr_fun (twice v) x.right)
  right_inv x := congrArg (SemidirectProduct.mk x.left) (DFunLike.congr_fun
    (show (twistHom v).comp (twistHom v⁻¹) = MonoidHom.id _ by simpa using twice v⁻¹) x.right)

lemma transport (s t : R) (η : I.Extension ρ t →* D) (v : B)
    (hv : ∀ b, probeAction ρ D (I.pair t (twist v b)) = probeAction ρ D (I.pair s b))
    (x y : I.Extension ρ s) :
    η (I.change ρ s t v (x*y)) = η (I.change ρ s t v x) * η (I.change ρ s t v y) := by
  have he := action_match ρ (hv x.right) (η.comp SemidirectProduct.inl) y.left
  rw [← map_mul]
  change η ⟨x.left * ρ (I.pair s x.right) y.left,twist v (x.right*y.right)⟩ =
    η ⟨x.left * ρ (I.pair t (twist v x.right)) y.left,twist v x.right * twist v y.right⟩
  rw [map_mul,SemidirectProduct.mk_eq_inl_mul_inr,SemidirectProduct.mk_eq_inl_mul_inr]
  simp only [MonoidHom.comp_apply] at he
  simp only [map_mul,he]

end Input
end ProfiniteFibres
