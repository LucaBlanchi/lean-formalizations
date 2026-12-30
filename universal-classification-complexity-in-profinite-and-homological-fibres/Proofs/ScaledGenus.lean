module

public import Proofs.PairedChanges
public import Proofs.ScaledComparison

@[expose] public noncomputable section

namespace ProfiniteFibres.Dilation
open Classical

variable {A : Type} [CommGroup A] {j : RankFour →* A} (h : Localized j)

variable {d : Torus →* MulAut A} (hd : Scales d)
  {r : MulAut RankFour →* MulAut A} (hr : ∀ u x, r u (j x) = j (u x))
  {P Y : Type} [Group P] {p : P →* Base Y} {t : P →* Torus}
  {X K : Type} [Group K] {π : FreeGroup X →* K}
  {ρ : FreeGroup X → Base Y →* MulAut RankFour}

open Filter CategoryTheory

def Allows (p : P →* Base Y) (t : P →* Torus) :=
  ∀ v : FreeGroup Y, ∃ b : P ≃* P, (∀ g, p (b g) = twist v (p g)) ∧ ∀ g, t (b g) = t g

lemma same (hl : Allows p t) (hm : Mounted π ρ) (a b : FreeGroup X) (he : π a = π b) :
    Nonempty (Ext (act hd r p t (ρ a)) ≃* Ext (act hd r p t (ρ b))) := by
  obtain ⟨R,Q,_,_,I,σ,w,_,hw,heq,_⟩ := hm
  obtain ⟨v,hv⟩ := I.equal_match ((heq _ _).mpr he)
  obtain ⟨e,hp,ht⟩ := hl v
  refine ⟨SemidirectProduct.congr (MulEquiv.refl _) e ?_⟩
  intro g
  simp only [act,MonoidHom.coe_mk,OneHom.coe_mk,hp,ht,hw,Input.action,MonoidHom.comp_apply,hv]
  rfl

include h in
theorem agree_with {D : Type} [Group D] (q : P →* D)
    (hl : ∀ v, ∃ b : P ≃* P, (∀ g, p (b g) = twist v (p g)) ∧ (∀ g, t (b g) = t g) ∧ ∀ g, q (b g) = q g) (hm : Mounted π ρ) (a b : FreeGroup X) :
    ∃ (ι : Type) (u : Ultrafilter ι) (V : ι → P ≃* P),
      Agrees (act hd r p t (ρ a)) (act hd r p t (ρ b)) u V ∧ ∀ i g, q (V i g) = q g := by
  obtain ⟨R,Q,_,_,I,σ,w,_,hw,heq,_⟩ := hm
  obtain ⟨u,v,hv⟩ := I.align (w a) (w b)
  choose V hp ht hq using fun i => hl (v i)
  refine ⟨_,u,V,?_,hq⟩
  intro F _ _ η
  have := finite_tests h F
  let f := r.comp (doubled σ)
  filter_upwards [hv _ (probeAction f F)] with i hi g x
  rw [act_apply,act_apply,ht,hp,hw,hw]
  have he := hi (p g)
  change η ((d (t g) * f (I.pair (w b) (twist (v i) (p g)))) x) =
    η ((d (t g) * f (I.pair (w a) (p g))) x)
  rw [(central hd _ _).eq,(central hd _ (f (I.pair (w a) _))).eq,MulAut.mul_apply,MulAut.mul_apply]
  exact action_match f he η _

include h in
theorem one_genus [Group.FG P] (hl : Allows p t) (hm : Mounted π ρ) (a b : FreeGroup X) :
    Nonempty (Hat (Ext (act hd r p t (ρ a))) ≅ Hat (Ext (act hd r p t (ρ b)))) := by
  obtain ⟨_,u,V,hv,_⟩ := agree_with h hd (r:=r) (p:=p) (t:=t) t
    (fun v => by obtain ⟨b,hb,ht⟩ := hl v; exact ⟨b,hb,ht,ht⟩) hm a b
  exact genus _ _ u V hv

end ProfiniteFibres.Dilation
