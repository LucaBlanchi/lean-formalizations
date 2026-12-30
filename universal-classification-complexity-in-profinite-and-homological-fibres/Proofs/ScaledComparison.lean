module

public import Proofs.Intrinsic
public import Proofs.LiftedRecognition

@[expose] public noncomputable section

namespace ProfiniteFibres.Dilation
open Classical

variable {A : Type} [CommGroup A] {j : RankFour →* A} (h : Localized j)

variable {d : Torus →* MulAut A} (hd : Scales d)
  {r : MulAut RankFour →* MulAut A} (hr : ∀ u x, r u (j x) = j (u x))
  {P Y : Type} [Group P] {p : P →* Base Y} {t : P →* Torus}
  {X K : Type} [Group K] {π : FreeGroup X →* K}
  {ρ : FreeGroup X → Base Y →* MulAut RankFour}

open Machine

variable [IsMulTorsionFree A] [Nontrivial A] [Nonempty Y]

include h hr in
lemma compare (hp : Function.Surjective p) (ht : TrivialRadical t.ker)
    (hs : FiniteRecipe ρ) (hm : Mounted π ρ) (a b : FreeGroup X)
    (hc : AbstractComm (Ext (act hd r p t (ρ a))) (Ext (act hd r p t (ρ b)))) :
    π a = π b := by
  have := free_infinite Y
  have ha (u : Base Y) : Unimodular (ρ a u) :=
    unimodular (blocks_of_recipe hs (fun _ => a)) 0 u
  have hb (u : Base Y) : Unimodular (ρ b u) :=
    unimodular (blocks_of_recipe hs (fun _ => b)) 0 u
  obtain ⟨R,Q,_,_,I,σ,w,hσ,hw,heq,hn⟩ := hm
  have hw' : ρ = fun x => I.action (doubled σ) (w x) := funext hw
  subst ρ
  obtain ⟨U,V,_,_,⟨e⟩⟩ := hc
  let s := w a
  let z := w b
  let f := p.comp (down U)
  let g := p.comp ((down V).comp e.toMonoidHom)
  have hg : ((down V).comp e.toMonoidHom).range.FiniteIndex := by
    rw [down_surj _ _ e.surjective]
    infer_instance
  have : f.range.FiniteIndex := Input.finite_image p hp _
  have : g.range.FiniteIndex := Input.finite_image p hp _
  have := Input.finite_image I.left I.left_onto f
  have := Input.finite_image I.left I.left_onto g
  have := Input.finite_image (I.right s) (I.right_onto s) f
  have := Input.finite_image (I.right z) (I.right_onto z) g
  have h₁ : PreservesFibre (act hd r p t (I.action (doubled σ) s)) := intrinsic hd (r:=r) (φ:=I.action (doubled σ) s) hp (double_radical _) ht
  have h₂ : PreservesFibre (act hd r p t (I.action (doubled σ) z)) := intrinsic hd (r:=r) (φ:=I.action (doubled σ) z) hp (double_radical _) ht
  obtain ⟨n,F,G,m,hm,hF,hG⟩ := cleared_pair h (f:=induced h₂ e) (g:=induced h₁ e.symm)
    (mul_ne_zero (scale_ne V) (scale_ne U))
    (fun x => (induced_inverse h₂ e h₁ x).trans (pow_mul _ _ _).symm)
  have hin : Function.Injective F := by
    intro x y he
    have hh := congrArg j he
    rw [hF,hF] at hh
    exact h.inj (induced_injective h₂ e (pow_left_injective (power_ne n) hh))
  apply (heq a b).mp
  apply Or.resolve_right _ (hn a b)
  apply I.recognition s z f g
  exact block_test hσ _ _ _ _ F (fun x =>
    clears h hd hr hm hG hF (u:=down U x) (v:=down V (e x))
      (ha _) (hb _) (induced_acts h₂ e x)) hin hm one_ne_zero
      (fun x => ⟨G x,by rw [hG,pow_one]⟩)

end ProfiniteFibres.Dilation
