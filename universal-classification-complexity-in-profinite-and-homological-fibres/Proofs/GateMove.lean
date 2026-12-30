module

public import Proofs.GateOrbit

@[expose] public noncomputable section

namespace ProfiniteFibres.Machine
open Classical
namespace Gate
variable {G U : Type} [Group G] [Group U] (J : Subgroup G) (f : U →* G)

def scale (x : G) (s : State G) : State G := (x*s.1,s.2)

variable [Countable G]

lemma columns : ∃ e : (Bool × ℕ) ≃ Index f, ∀ b k, color J f (e (b,k)) = b := by
  let i (p : Bool × ℕ) := ((enumerable J f p.1).symm p.2).val
  have he (p : Bool × ℕ) : color J f (i p) = p.1 := ((enumerable J f p.1).symm p.2).property
  have hi : Function.Injective i := by
    rintro ⟨b,k⟩ ⟨c,m⟩ h
    have e : b = c := (he _).symm.trans ((congrArg (color J f) h).trans (he _))
    subst c
    exact Prod.ext rfl ((enumerable J f b).symm.injective (Subtype.ext h))
  have hs : Function.Surjective i := by
    intro x
    exact ⟨(color J f x,enumerable J f _ ⟨x,rfl⟩),
      congrArg Subtype.val ((enumerable J f _).symm_apply_apply ⟨x,rfl⟩)⟩
  exact ⟨Equiv.ofBijective _ ⟨hi,hs⟩,fun b k => he (b,k)⟩

lemma coords (hf : Function.Injective f) :
    ∃ e : (U × Bool × ℕ) ≃ State G,
      (∀ u p, marked J (e (u,p)) ↔ f u ∈ J ∧ p.1 = true) ∧
      (∀ u v p, e (u*v,p) = scale (f u) (e (v,p))) := by
  obtain ⟨i,hi⟩ := columns J f
  let e := (Equiv.prodCongr (Equiv.refl U) i).trans (Equiv.ofBijective _ (pack_bij J f hf))
  refine ⟨e,fun u p => ?_,fun u v p => ?_⟩
  · change marked J (pack J f (u,i p)) ↔ _
    rw [pack_mark,hi]
  · change pack J f (u*v,i p) = scale (f u) (pack J f (v,i p))
    exact Prod.ext (by simp [pack,scale,mul_assoc]) rfl

lemma relabel (g : U →* G) (hf : Function.Injective f) (hg : Function.Injective g)
    (h : ∀ u, f u ∈ J ↔ g u ∈ J) :
    ∃ t : Equiv.Perm (State G), (∀ x, marked J (t x) ↔ marked J x) ∧
      ∀ u x, t (scale (f u) x) = scale (g u) (t x) := by
  obtain ⟨a,ma,sa⟩ := coords J f hf
  obtain ⟨b,mb,sb⟩ := coords J g hg
  refine ⟨a.symm.trans b,?_,?_⟩
  · intro x
    obtain ⟨⟨u,p⟩,rfl⟩ := a.surjective x
    rw [Equiv.trans_apply,Equiv.symm_apply_apply,ma,mb,h]
  · intro u x
    obtain ⟨⟨v,p⟩,rfl⟩ := a.surjective x
    rw [← sa,Equiv.trans_apply,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply,sb]

end Gate

end ProfiniteFibres.Machine
