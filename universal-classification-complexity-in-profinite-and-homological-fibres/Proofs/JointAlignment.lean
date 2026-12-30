module

public import Proofs.EnlargedAction
public import Mathlib.Order.Filter.Prod

@[expose] public noncomputable section

namespace ProfiniteFibres.Tower
open Classical
open Filter Monoid FreeBase SemidirectProduct ProfiniteFibres.Dilation

variable {Y K : Type} [Group K]
variable (δ : Torus →* MulAut K)
variable {X H : Type} [Group H] {π : FreeGroup X →* H}
  {ρ : FreeGroup X → Base Y →* MulAut RankFour}
variable {A : Type} [CommGroup A] {j : RankFour →* A} (h : Localized j)
  {d : Torus →* MulAut A} (hd : Scales d)
  {r : MulAut RankFour →* MulAut A} (hr : ∀ u x, r u (j x) = j (u x))

variable {V : ℕ → Subgroup (P Y δ)} {k : ℕ → ℕ} (hk : Neutral Y δ k V)

abbrev model (hd : Scales d) (r : MulAut RankFour →* MulAut A) (δ : Torus →* MulAut K)
    (ρ : FreeGroup X → Base Y →* MulAut RankFour) (a : FreeGroup X) :=
  Dilation.representation hd r δ (bigAction ρ a)

include h hk in
lemma joint (hm : Mounted π ρ) (a b : FreeGroup X) :
    ∃ (ι : Type) (u : Ultrafilter ι) (c : ι → P Y δ ≃* P Y δ),
      Agrees (model hd r δ ρ a) (model hd r δ ρ b) u c ∧
      (∀ i g, retract _ δ (c i g) = retract _ δ g) ∧
      ∀ n, ∀ᶠ i in (u : Filter ι), ∀ g, c i g ∈ V n ↔ g ∈ V n := by
  obtain ⟨R,Q,_,_,I,σ,w,_,hw,_,_⟩ := hm
  obtain ⟨u,v,hv⟩ := I.align (w a) (w b)
  let F := (u : Filter (Input.Stages R)) ×ˢ (atTop : Filter ℕ)
  let c (i : Input.Stages R × ℕ) := full_twist _ δ (shiftWord Y (k i.2) (v i.1))
  refine ⟨_,Ultrafilter.of F,c,?_,fun i => full_retract δ _,?_⟩
  · intro T _ _ η
    have := finite_tests h T
    let f := r.comp (doubled σ)
    apply Eventually.filter_mono (Ultrafilter.of_le F)
    filter_upwards [(hv _ (probeAction f T)).prod_inl (atTop : Filter ℕ)] with i hi g x
    have hp : diagonal (remember Y) (Dilation.proj _ δ (c i g)) =
        twist (v i.1) (diagonal (remember Y) (Dilation.proj _ δ g)) := by
      unfold c
      rw [twist_proj,diag_twist,remembered]
    have ht : weight _ δ (c i g) = weight _ δ g := rfl
    simp only [model,Dilation.representation,act_apply,ht,bigAction,MonoidHom.comp_apply,hp,hw]
    let t := weight _ δ g
    let y := diagonal (remember Y) (Dilation.proj _ δ g)
    change η ((d t * f (I.pair (w b) (twist (v i.1) y))) x) = η ((d t * f (I.pair (w a) y)) x)
    rw [(central hd _ _).eq,(central hd _ (f (I.pair (w a) _))).eq,MulAut.mul_apply,MulAut.mul_apply]
    exact action_match f (hi y) η _
  intro n
  apply Eventually.filter_mono (Ultrafilter.of_le F)
  filter_upwards [(hk n).prod_inr (u : Filter (Input.Stages R))] with i hi
  exact hi (v i.1)

end ProfiniteFibres.Tower
