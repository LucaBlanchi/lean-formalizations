module
public import Proofs.Bands.DoubleMap

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

variable {G H : Type} [Group G] [Group H]

lemma twist_restrict (i : G →* H) (hi : Injective i) {K : Type} [Group K] (p : G →* K)
    (x y : G) (z : K) :
    twist (p ∘ invFun i) (i x) (i y,z) = (i (x*y),p x * z) := by
  change (i x * i y,p (invFun i (i x * i y)) * (p (invFun i (i y)))⁻¹ * z) = _
  rw [← map_mul,leftInverse_invFun hi _,leftInverse_invFun hi _,map_mul p,mul_inv_cancel_right]

lemma double_inj (i : G →* H) (hi : Injective i) :
    ∃ j : DoubleFree G →* Coprod H H, Injective j := by
  obtain ⟨j,l,r⟩ := universal unitMap unitMap (Coprod.inl.comp i : G →* Coprod H H)
    (Coprod.inr.comp i) (by ext; simp [unitMap])
  let a := Coprod.lift (twist (in₁ ∘ invFun i)) (twist (in₂ ∘ invFun i))
  obtain ⟨b,bl,br⟩ := universal unitMap unitMap (MonoidHom.id G) (MonoidHom.id G) (by rfl)
  have e (x : DoubleFree G) : ∀ (y : G) (z : DoubleFree G),
      a (j x) (i y,z) = (i (b x * y),x*z) := by
    induction x using double_ind with
    | l x =>
      intro y z
      rw [show b (in₁ x) = x from DFunLike.congr_fun bl x]
      change a ((j.comp (first unitMap unitMap)) x) (i y,z) = _
      rw [l]
      exact twist_restrict i hi in₁ x y z
    | r x =>
      intro y z
      rw [show b (in₂ x) = x from DFunLike.congr_fun br x]
      change a ((j.comp (second unitMap unitMap)) x) (i y,z) = _
      rw [r]
      exact twist_restrict i hi in₂ x y z
    | mul x t hx ht =>
      intro y z
      rw [map_mul,map_mul,Equiv.Perm.mul_apply,ht,hx,map_mul b,mul_assoc,mul_assoc]
    | inv x hx =>
      intro y z
      rw [map_inv,map_inv,map_inv b]
      apply (a (j x)).injective
      rw [hx,← Equiv.Perm.mul_apply,mul_inv_cancel,Equiv.Perm.one_apply,mul_inv_cancel_left,mul_inv_cancel_left]
  refine ⟨j,?_⟩
  intro x y he
  have u := e x 1 1
  rw [he,e] at u
  simpa using (congrArg Prod.snd u).symm

end DiagonalAmalgam.Bands
