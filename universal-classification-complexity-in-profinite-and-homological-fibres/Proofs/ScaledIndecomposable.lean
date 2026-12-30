module

public import Proofs.Indecomposable
public import Proofs.RetractProperties

@[expose] public noncomputable section

namespace ProfiniteFibres.Dilation
open Classical

variable {A : Type} [CommGroup A] {j : RankFour →* A} (h : Localized j)

open Monoid SemidirectProduct FreeBase Machine

variable {d : Torus →* MulAut A} (hd : Scales d)
  {r : MulAut RankFour →* MulAut A} (hr : ∀ u x, r u (j x) = j (u x))
  {X Y H K : Type} [Group H] [Group K] (δ : Torus →* MulAut K)
  {π : FreeGroup X →* H} {ρ : FreeGroup X → Base Y →* MulAut RankFour}

abbrev representation (hd : Scales d) (r : MulAut RankFour →* MulAut A)
    (δ : Torus →* MulAut K) (φ : Base Y →* MulAut RankFour) :=
  act hd r (proj Y δ) (weight Y δ) φ

def includeBase (Y : Type) (δ : Torus →* MulAut K) : Base Y →* Total Y δ :=
  SemidirectProduct.inl.comp Coprod.inl

lemma included (w : Base Y) : proj Y δ (includeBase Y δ w) = w := by
  simp [includeBase,proj_eq,forgetK]

include h hr in
lemma nonscalar_level (hm : Mounted π ρ) (hs : FiniteRecipe ρ) (a : FreeGroup X)
    (W : Subgroup (Total Y δ)) [W.FiniteIndex] :
    ∃ w ∈ W, ∀ u, representation hd r δ (ρ a) w ≠ d u := by
  obtain ⟨b,hb,hb'⟩ := no_trivial hm a (W.comap (includeBase Y δ))
  refine ⟨includeBase Y δ b,hb,?_⟩
  apply nonscalar h hd hr
  · exact unimodular (blocks_of_recipe hs (fun _ => a)) 0 _
  · rw [included]; exact hb'
  · rfl

include h hr in
lemma indecomp [Nonempty Y] [IsMulTorsionFree A] (hm : Mounted π ρ)
    (hs : FiniteRecipe ρ) (a : FreeGroup X) :
    Indecomposable (Ext (representation hd r δ (ρ a))) := by
  have := free_infinite Y
  have : Infinite (Base Y) := Infinite.of_injective _ Coprod.inl_injective
  apply indecomposable hd (proj_onto δ Y) independent_double (kernel_independent δ)
    (fun _ e => MulEquiv.ext (pure hd e)) (v:=SemidirectProduct.inr first)
    _ (nonscalar_level h hd hr δ hm hs a)
  intro x
  rw [pure hd (proj_zero δ _ _)]
  exact hd.1 _

end ProfiniteFibres.Dilation
