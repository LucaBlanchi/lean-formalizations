module

public import Proofs.Amalgam

@[expose] public noncomputable section

namespace ProfiniteFibres

open Monoid CoprodI

variable {A C D : Type} [Group A] [Group C] [Group D]

def branch (φ f : Bool → C →* A) (i : Bool) : C →* PushoutI (G:=Family A) φ :=
  (PushoutI.of (φ:=φ) i).comp (f i)

lemma embedded_pair (φ f : Bool → C →* A) (hi : ∀ i, Function.Injective (φ i))
    (hr : ∀ i x y, f i x = φ i y → x = 1) :
    Function.Injective (lift (M:=Family C) (branch φ f)) := by
  classical
  let ψ := lift (M:=Family C) (branch φ f)
  have he (w : Word (Family C)) :
      ∃ v : Word (Family A), PushoutI.Reduced φ v ∧
        PushoutI.ofCoprodI (φ:=φ) v.prod = ψ w.prod ∧
        v.fstIdx = w.fstIdx ∧ (v = .empty → w = .empty) := by
    induction w using Word.consRecOn with
    | empty => exact ⟨.empty,fun _ h => by simp at h,by simp,rfl,fun _ => rfl⟩
    | cons i m w hidx hm ih =>
      obtain ⟨v,hv,he,hv',_⟩ := ih
      have hn : f i m ≠ 1 := fun e => hm (hr i m 1 (e.trans (map_one _).symm))
      refine ⟨Word.cons (i:=i) (f i m) v (by rwa [hv']) hn,?_,?_,rfl,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with e|e
        · subst x
          rintro ⟨a,ha⟩; exact hm (hr i m a ha.symm)
        · exact hv x e
      · rw [Word.prod_cons,Word.prod_cons,map_mul,map_mul,he,PushoutI.ofCoprodI_of]
        simp [ψ,branch]
      · intro h
        have := congrArg Word.fstIdx h
        cases this
  rw [injective_iff_map_eq_one]
  intro x hx
  let w := Word.equiv x
  have hw : w.prod = x := Word.equiv.symm_apply_apply _
  obtain ⟨v,hv,hv',_,he'⟩ := he w
  have h : v = .empty := hv.eq_empty_of_mem_range hi ⟨1,by
    rw [hv',hw,map_one]; exact hx.symm⟩
  rw [← hw,he' h,Word.prod_empty]

lemma joint_surj (A : Type) [Group A] : Function.Surjective (joint A) := by
  intro x
  let f : CoprodI (Family A) →* Double A := lift singleCopy
  have he : (joint A).comp f = MonoidHom.id _ := by
    apply CoprodI.ext_hom
    intro i
    apply MonoidHom.ext
    intro t; simp [f,joint_copy]
  exact ⟨f x,DFunLike.congr_fun he x⟩

abbrev PairZ := CoprodI (Family Z)

instance pair_fg : Group.FG PairZ := by
  have := generated (Double Z)
  exact IsMulFG.of_surjective _ (joint_surj Z)

end ProfiniteFibres
