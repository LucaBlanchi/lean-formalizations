module

public import Proofs.Labels
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.SemidirectProduct

@[expose] public noncomputable section

namespace FoxPolytopes

open Monoid

abbrev Cyclic := Multiplicative ℤ
abbrev Free (A : Type) [Group A] := Coprod A Cyclic
abbrev RingOf (G : Type) := MonoidAlgebra ℤ G

variable {A G : Type} [Group A] [Group G]

def y (A : Type) [Group A] : Free A := Coprod.inr (Multiplicative.ofAdd (1:ℤ))

def IsFox (ρ : Free A →* G) (d : Free A → RingOf G) :=
  (∀ a, d (Coprod.inl a) = 0) ∧ d (y A) = 1 ∧
  ∀ x z, d (x*z) = d x + MonoidAlgebra.of ℤ G (ρ x) * d z

def action (G : Type) [Group G] : G →* MulAut (Multiplicative (RingOf G)) :=
  { toFun := fun g =>
      { toFun := fun x => Multiplicative.ofAdd (MonoidAlgebra.of ℤ G g * x.toAdd)
        invFun := fun x => Multiplicative.ofAdd (MonoidAlgebra.of ℤ G g⁻¹ * x.toAdd)
        left_inv := fun x => by
          change Multiplicative.ofAdd (MonoidAlgebra.of ℤ G g⁻¹ * (MonoidAlgebra.of ℤ G g * x.toAdd)) = x
          rw [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]; rfl
        right_inv := fun x => by
          change Multiplicative.ofAdd (MonoidAlgebra.of ℤ G g * (MonoidAlgebra.of ℤ G g⁻¹ * x.toAdd)) = x
          rw [← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul]; rfl
        map_mul' := fun x z => congrArg Multiplicative.ofAdd (mul_add _ x.toAdd z.toAdd) }
    map_one' := by
      apply MulEquiv.ext
      intro x
      change Multiplicative.ofAdd (MonoidAlgebra.of ℤ G 1 * x.toAdd) = x
      rw [map_one,one_mul]; rfl
    map_mul' := by
      intro g h
      apply MulEquiv.ext
      intro x
      exact congrArg Multiplicative.ofAdd
        ((congrArg (· * x.toAdd) (map_mul (MonoidAlgebra.of ℤ G) g h)).trans (mul_assoc _ _ _)) }

lemma free_ext {ρ σ : Free A →* G} (h : ∀ a, ρ (Coprod.inl a) = σ (Coprod.inl a))
    (e : ρ (y A) = σ (y A)) : ρ = σ := by
  apply Coprod.hom_ext (MonoidHom.ext h)
  exact (zpowersHom G).symm.injective e

lemma exists_fox (ρ : Free A →* G) : ∃ d, IsFox ρ d := by
  let L : A →* SemidirectProduct _ _ (action G) :=
    SemidirectProduct.inr.comp (ρ.comp Coprod.inl)
  let t : SemidirectProduct _ _ (action G) := ⟨Multiplicative.ofAdd 1,ρ (y A)⟩
  let f := Coprod.lift L (zpowersHom _ t)
  have hy : f (y A) = t := by
    unfold f y; rw [Coprod.lift_apply_inr,zpowersHom_apply]
    exact zpow_one t
  have he : SemidirectProduct.rightHom.comp f = ρ := by
    apply free_ext
    · intro a; rw [MonoidHom.comp_apply]; unfold f; rw [Coprod.lift_apply_inl]; rfl
    rw [MonoidHom.comp_apply,hy]; rfl
  refine ⟨fun g => (f g).left.toAdd,?_,?_,?_⟩
  · intro a; dsimp only [f]; rw [Coprod.lift_apply_inl]; rfl
  · dsimp only; rw [hy]; rfl
  intro x z
  have hx : (f x).right = ρ x := DFunLike.congr_fun he x
  dsimp only
  rw [map_mul,SemidirectProduct.mul_left,hx]
  rfl

end FoxPolytopes
