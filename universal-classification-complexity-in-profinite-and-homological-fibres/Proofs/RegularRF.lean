module

public import Proofs.RegularShift

@[expose] public noncomputable section

namespace ProfiniteFibres.FreeBase
open Classical

open Monoid SemidirectProduct
variable {X Y K : Type} [Group K]

lemma separate [Group.ResiduallyFinite K] (S : Set K) (hS : S.Finite) :
    ∃ (F : Type) (_ : Group F) (_ : Finite F) (p : K →* F), Set.InjOn p S := by
  let T := {z : K × K | z ∈ S ×ˢ S ∧ z.1 ≠ z.2}
  have ht : T.Finite := (hS.prod hS).subset (fun _ hz => hz.1)
  have := ht.to_subtype
  choose L hL using fun z : T => Group.exists_finiteIndexNormalSubgroup_notMem
    (z.val.1 * z.val.2⁻¹) (mt mul_inv_eq_one.mp z.property.2)
  let F := (z : T) → K ⧸ (L z).toSubgroup
  let p : K →* F := MonoidHom.pi fun z => QuotientGroup.mk' (L z).toSubgroup
  refine ⟨F,inferInstance,inferInstance,p,?_⟩
  intro a ha b hb he
  by_contra hn
  let z : T := ⟨(a,b),⟨ha,hb⟩,hn⟩
  apply hL z
  apply (QuotientGroup.eq_one_iff _).mp
  change p (a*b⁻¹) z = 1
  rw [map_mul,map_inv,he,mul_inv_cancel]; rfl

omit [Group K] in
lemma support (w : Free X K) : ∃ S : Set K, S.Finite ∧
    ∀ f : K → K, (∀ a ∈ S, f a = a) →
    FreeGroup.map (Prod.map f (id : X → X)) w = w := by
  induction w using FreeGroup.induction_on with
  | one => exact ⟨∅,Set.finite_empty,fun f _ => map_one _⟩
  | of a =>
    exact ⟨{a.1},Set.finite_singleton _,fun f hf =>
      by rw [FreeGroup.map.of,Prod.map_apply,hf a.1 (by simp)]; rfl⟩
  | inv_of _ ih =>
    obtain ⟨S,hS,h⟩ := ih
    exact ⟨S,hS,fun f hf => by rw [map_inv,h f hf]⟩
  | mul _ _ h₁ h₂ =>
    obtain ⟨S,hS,h⟩ := h₁
    obtain ⟨T,hT,k⟩ := h₂
    exact ⟨S ∪ T,hS.union hT,fun f hf => by rw [map_mul,h f (fun a ha => hf a (.inl ha)),
      k f (fun a ha => hf a (.inr ha))]⟩

def push {F : Type} [Group F] (p : K →* F) : Regular X K →* Regular X F :=
  SemidirectProduct.lift (SemidirectProduct.inl.comp (FreeGroup.map (Prod.map p id)))
    (SemidirectProduct.inr.comp p) (by
      intro k
      apply FreeGroup.ext_hom; rintro ⟨l,x⟩
      simp only [MonoidHom.comp_apply,shift_apply,FreeGroup.map.of,Prod.map_apply,map_mul,
        MulEquiv.coe_toMonoidHom,MulAut.conj_apply,← map_inv SemidirectProduct.inr,← SemidirectProduct.inl_aut])

lemma residual_regular [Finite X] [Group.ResiduallyFinite K] :
    Group.ResiduallyFinite (Regular X K) := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
  rintro ⟨a,k⟩ h
  by_cases hk : k = 1
  · subst k
    obtain ⟨S,hS,hs⟩ := support a
    obtain ⟨F,_,_,p,hp⟩ := separate S hS
    let l := Function.invFunOn p S
    have hl := hs (l ∘ p) (fun _ h => hp.leftInvOn_invFunOn h)
    have hh : push p (SemidirectProduct.inl a) ≠ 1 := by
      intro e
      rw [push,SemidirectProduct.lift_inl,MonoidHom.comp_apply] at e
      have he := inl_injective (e.trans (map_one _).symm)
      apply h
      change SemidirectProduct.inl a = (1:Regular X K)
      have ee : FreeGroup.map (Prod.map l (id : X → X)) (FreeGroup.map (Prod.map p id) a) = a := by
        rw [FreeGroup.map.comp]; exact hl
      rw [he,map_one] at ee
      rw [← ee,map_one]
    have := residual_free (Letters X F)
    have := residual_base (shift X F)
    obtain ⟨N,hN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem _ hh
    exact ⟨_,_,inferInstance,(QuotientGroup.mk' N.toSubgroup).comp (push p),
      fun e => hN ((QuotientGroup.eq_one_iff _).mp e)⟩
  obtain ⟨N,hN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem _ hk
  exact ⟨_,_,inferInstance,(QuotientGroup.mk' N.toSubgroup).comp rightHom,
    fun e => hN ((QuotientGroup.eq_one_iff _).mp e)⟩

end ProfiniteFibres.FreeBase
