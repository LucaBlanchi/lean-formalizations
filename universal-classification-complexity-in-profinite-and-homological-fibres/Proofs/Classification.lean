module

public import Proofs.Family

@[expose] public noncomputable section

namespace ProfiniteFibres

open Monoid

variable {K X : Type} [Group K] [Infinite K] [Group.IsFinitelyPresented K]

theorem mounted_classification (hi : Invisible K) (z : K) (hz : z⁻¹ ≠ z)
    (π : FreeGroup X →* K) :
    ∃ (Y : Type) (_ : Finite Y) (_ : Nonempty Y) (ρ : FreeGroup X → Base Y →* MulAut RankFour),
      FiniteRecipe ρ ∧ Classifies π ρ ∧ Mounted π ρ := by
  obtain ⟨m,S,hS,⟨e⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G:=Double K)
  have := hS.to_subtype
  have : Infinite (Double K) := Infinite.of_injective _ Coprod.inl_injective
  have hc : Function.Injective
      (MulAut.conj : PresentedGroup S →* MulAut (PresentedGroup S)) := by
    intro x y he
    apply e.symm.injective
    apply centre_double
    ext t
    have hh := DFunLike.congr_fun he (e t)
    apply e.injective
    simpa [MulAut.conj_apply] using hh
  have hh : Invisible (PresentedGroup S) := by
    intro D _ _ p q
    simpa using invisible_double hi D (p.comp e.toMonoidHom) (e.symm q)
  have := rank_bound (e.symm.toMonoidHom.comp (PresentedGroup.mk S))
    (e.symm.surjective.comp (PresentedGroup.mk_surjective S)) centre_double
  let f : K →* PresentedGroup S := e.toMonoidHom.comp Coprod.inl
  have hf : Function.Injective f := e.injective.comp Coprod.inl_injective
  have hs : ∀ a b, (f a * e (Coprod.inr z))⁻¹ ≠ f b * e (Coprod.inr z) := by
    intro a b he
    apply marked_sep z hz a b
    apply e.injective
    simpa [marked,f] using he
  exact ⟨Alphabet S,inferInstance,inferInstance,mounted_quotient S hc hh π f hf _ hs⟩

theorem classification (hi : Invisible K) (z : K) (hz : z⁻¹ ≠ z)
    (π : FreeGroup X →* K) :
    ∃ (Y : Type) (_ : Finite Y) (ρ : FreeGroup X → Base Y →* MulAut RankFour),
      FiniteRecipe ρ ∧ Classifies π ρ := by
  obtain ⟨Y,hY,_,ρ,hr,h,_⟩ := mounted_classification hi z hz π
  exact ⟨Y,hY,ρ,hr,h⟩

end ProfiniteFibres
