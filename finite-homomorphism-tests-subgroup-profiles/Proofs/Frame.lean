module

public import Proofs.Models
public import Proofs.DualMatch

@[expose] public noncomputable section

namespace TwoProfiles.Siblings
open Module Classical
open Tests (Vec Layers)

/-- Coordinates on the two layers of the rank n free module over ℤ/p². -/
structure Frame (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra (ZMod p) K] where
  V : Type
  [add : AddCommGroup V]
  [fin : Finite V]
  top : V →+ K
  soc : K →+ V
  onto : Function.Surjective top
  inj : Function.Injective soc
  exactness : ∀ x, top x = 0 ↔ ∃ z, soc z = x
  times : ∀ x, p • x = soc (top x)
  lift : ∀ S : K ≃ₗ[ZMod p] K, ∃ t : V →+ V, ∀ x, top (t x) = S (top x)

attribute [instance] Frame.add Frame.fin
namespace Frame

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]

def regular (e : Vec p n ≃ₗ[ZMod p] K) : Frame p K := by
  let V := Fin (n+1) → ZMod (p^2)
  let A := Layers.square p n
  let top : V →+ K := e.toAddEquiv.toAddMonoidHom.comp A.top
  let soc : K →+ V := A.soc.comp e.symm.toAddEquiv.toAddMonoidHom
  have sur : Function.Surjective top := e.surjective.comp A.onto
  have inj : Function.Injective soc := A.inj.comp e.symm.injective
  have key (x : V) : p • x = soc (top x) := by
    change p • x = A.soc (e.symm (e (A.top x)))
    rw [e.symm_apply_apply]
    exact funext fun i => (Layers.embed_red (x i)).symm
  have ex (x : V) : top x = 0 ↔ ∃ z, soc z = x := by
    change e (A.top x) = 0 ↔ ∃ z, A.soc (e.symm z) = x
    erw [← map_zero e,e.injective.eq_iff,A.exactness]
    exact ⟨by rintro ⟨z,hz⟩; exact ⟨e z,by erw [e.symm_apply_apply,hz]⟩,
      by rintro ⟨z,hz⟩; exact ⟨_,hz⟩⟩
  have lift (S : K ≃ₗ[ZMod p] K) : ∃ t : V →+ V, ∀ x, top (t x) = S (top x) := by
    have kill (x : K) : (p^2 : ℕ) • x = 0 := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod p),Nat.cast_pow,ZMod.natCast_self,zero_pow (by decide),
        zero_smul]
    let _ := AddCommGroup.zmodModule kill
    let L := top.toZModLinearMap (p^2)
    let T := (S.toAddEquiv.toAddMonoidHom.comp top).toZModLinearMap (p^2)
    obtain ⟨t,ht⟩ := Module.projective_lifting_property L T sur
    refine ⟨t.toAddMonoidHom,fun x => ?_⟩
    exact congrArg (fun f : V →ₗ[ZMod (p^2)] K => f x) ht
  exact ⟨V,top,soc,sur,inj,ex,key,lift⟩

lemma exists_frame [Finite K] (h : finrank (ZMod p) K = n+1) :
    ∃ C : Frame p K, Nat.card C.V = p^(2*(n+1)) := by
  let e : Vec p n ≃ₗ[ZMod p] K := LinearEquiv.ofFinrankEq _ _ (by simp [Vec,h])
  refine ⟨regular e,?_⟩
  change Nat.card (Fin (n+1) → ZMod (p^2)) = _
  rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod,pow_mul]

variable (C : Frame p K)

lemma ts (x : K) : C.top (C.soc x) = 0 := (C.exactness _).mpr ⟨x,rfl⟩

lemma lift_equiv (S : K ≃ₗ[ZMod p] K) :
    ∃ t : C.V ≃+ C.V, (∀ x, C.top (t x) = S (C.top x)) ∧ ∀ z, t (C.soc z) = C.soc (S z) := by
  obtain ⟨t,ht⟩ := C.lift S
  have hs (z) : t (C.soc z) = C.soc (S z) := by
    obtain ⟨x,rfl⟩ := C.onto z
    rw [← C.times,map_nsmul,C.times,ht]
  have hi : Function.Injective t := by
    intro x y he
    have hz : C.top (x-y) = 0 := by
      apply S.injective
      rw [← ht,map_sub t,he,sub_self,map_zero,map_zero]
    obtain ⟨z,hz⟩ := (C.exactness _).mp hz
    have h : S z = 0 := C.inj (by rw [← hs,hz,map_sub t,he,sub_self,map_zero])
    apply sub_eq_zero.mp
    rw [← hz,show z = 0 from S.injective (h.trans (map_zero S).symm),map_zero]
  exact ⟨AddEquiv.ofBijective t ⟨hi,Finite.injective_iff_surjective.mp hi⟩,ht,hs⟩

end Frame
end TwoProfiles.Siblings
