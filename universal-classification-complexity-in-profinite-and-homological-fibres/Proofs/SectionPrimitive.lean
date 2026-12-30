module

public import Proofs.Relative

@[expose] public noncomputable section

namespace ProfiniteFibres.Bounded
open Classical
variable {G D : Type} [Group G] [Group D] {f g : C G}

omit [Group G] [Group D] in
lemma pull_sub (φ : G → D) (f g : C D) : pull φ (f-g) = pull φ f - pull φ g := rfl
omit [Group G] [Group D] in
lemma pull_zero (φ : G → D) : pull φ 0 = 0 := rfl

lemma Cochain.sub (hf : Cochain ⊤ f) (hg : Cochain ⊤ g) : Cochain ⊤ (f-g) := by
  refine ⟨hf.1.sub hg.1,fun x hx => ?_,by simp [hf.2.2,hg.2.2]⟩
  rw [pull_sub,hf.2.1 _ hx,hg.2.1 _ hx]

lemma Cochain.pull {f : C D} (h : Cochain ⊤ f) (φ : G →* D) :
    Cochain ⊤ (pull φ f) := by
  refine ⟨?_,fun x _ => ?_,h.2.2⟩
  · intro n
    obtain ⟨c,hc⟩ := h.1 n
    exact ⟨c,pull_bound φ hc⟩
  rw [pull_mul,h.2.1 _ (Subgroup.mem_top _)]

def Projection (r : G →* G) :=
  (∀ x, r (r x) = r x) ∧ ∀ x y, r x = 1 → r y = 1 → x*y = y*x

lemma twice {r : G →* G} (h : Projection r) (f : C G) : pull r (pull r f) = pull r f := by
  rw [pull_comp,show (r ∘ r) = r from funext h.1]

theorem primitive {r : G →* G} (h : Projection r) (hf : Cochain ⊤ f) (he : diff f = 0) :
    ∃ g, Cochain ⊤ g ∧ pull r g = 0 ∧ diff g = f - pull r f ∧
      ∀ n c, HasBound f (n+1) c → HasBound g n (n*c + n*c) := by
  let p := r.rangeRestrict
  have hc : ∀ x y : p.ker, x*y = y*x := by
    intro x y
    apply Subtype.ext
    exact h.2 _ _ (congrArg Subtype.val (show p x.val = 1 from x.property))
      (congrArg Subtype.val (show p y.val = 1 from y.property))
  obtain ⟨_,_,_,_,_,_,_,down,K,_,_,hk,hz,_,hi,_,hs,_,hd⟩ :=
    abelian (p:=p) r.rangeRestrict_surjective hc
  have ho : Cochain ⊤ (K f) := by
    refine ⟨?_,hi _ _ hf.2.1,hz f⟩
    intro n
    obtain ⟨c,hc⟩ := hf.1 (n+1)
    exact ⟨_,hk f n c hc⟩
  refine ⟨pull r (K f)-K f,(ho.pull r).sub ho,by rw [pull_sub,twice h,sub_self],?_,
    fun n c ha => (pull_bound r (hk _ _ _ ha)).sub (hk _ _ _ ha)⟩
  have e := hd f hf.1
  have h0 := hs f f hf.1 hf.1
  rw [sub_self,sub_self] at h0
  rw [he,h0,add_zero] at e
  have hp : (p ∘ r) = p := funext fun x => Subtype.ext (h.1 x)
  rw [diff_sub,← pull_diff,e,pull_sub,pull_comp,hp]
  rw [sub_sub_sub_cancel_left]

end ProfiniteFibres.Bounded
