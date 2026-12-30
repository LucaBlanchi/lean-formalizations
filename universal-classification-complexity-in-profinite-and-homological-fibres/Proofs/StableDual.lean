module

public import Proofs.ChainsComparison
public import Proofs.Stable

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
namespace Chains
def StableChains {G D E : Type} [Group G] [Group D] [Group E] (p : G →* D)
    (u : E →* D) (R : Type) [CommRing R] :=
  ∀ n : ℕ, (∀ z : C G R, Closed n z → (∃ y, bd R (n+1) y = push R p z) →
      ∃ y, bd R (n+1) y = z) ∧
    (∀ z : C E R, Closed n z → ∃ w y, Closed n w ∧
      bd R (n+1) y = push R u z - push R p w)
variable {G D R M : Type} [Group G] [Group D] [CommRing R] [AddCommGroup M] [Module R M]
  {n : ℕ} {p : G →* D}
open Finsupp

variable {f g : Raw G M} {z : C G R}
variable {E : Type} [Group E] {u : E →* D}
variable (h : Cogenerates R M) (hc : Stable p u M)
include h hc

lemma stable_reflect (hz : Closed n z) {y : C D R} (hy : bd R (n+1) y = push R p z) :
    ∃ t, bd R (n+1) t = z := by
  apply separate h (LinearMap.range (bd R (n+1))) z
  intro L hL
  obtain ⟨b,hb,he⟩ := (hc n).1 _ (dual_cycle (n:=n) L (fun t => hL _ ⟨t,rfl⟩))
  have ee := eval_exact he hz
  rw [eval_sub,eval_pre,eval_proj,LinearMap.sub_apply,LinearMap.comp_apply,
    LinearMap.comp_apply,hz.1,← hy,eval_bd hb,sub_zero] at ee
  exact ee

variable [Module.Injective ℤ M]
lemma stable_hit {w : C E R} (hw : Closed n w) :
    ∃ (z : C G R) (y : C D R), Closed n z ∧ bd R (n+1) y = push R u w - push R p z := by
  let S := (cycles G R n).map (push R p) ⊔ LinearMap.range (bd R (G:=D) (n+1))
  have e : push R u w ∈ S := by
    apply separate h
    intro L hL
    have hu := dual_cycle (n:=n) L (fun t => hL _ ((show LinearMap.range (bd R (G:=D) (n+1)) ≤ S from le_sup_right) ⟨t,rfl⟩))
    have hh := dual_exact (n:=n) (L.comp (push R p)) (fun z hz =>
      hL _ ((show (cycles G R n).map (push R p) ≤ S from le_sup_left) ⟨z,hz,rfl⟩))
    have he : pre p (post L.toAddMonoidHom (simplex R n)) =
        post (L.comp (push R p)).toAddMonoidHom (simplex R n) := by
      change res p (post L.toAddMonoidHom (simplex R n)) = _
      rw [← post_res,← push_simplex]; rfl
    have ht := eval_exact (((hc n).2 _ hu).mp (he.symm ▸ hh)) hw
    rw [eval_pre,LinearMap.comp_apply,eval_proj,LinearMap.comp_apply,(push_closed hw u).1] at ht
    exact ht
  obtain ⟨_,⟨z,hz,rfl⟩,_,⟨y,rfl⟩,he⟩ := Submodule.mem_sup.mp e
  exact ⟨z,y,hz,by rw [← he,add_sub_cancel_left]⟩


theorem stable_dual : StableChains p u R :=
  fun _ => ⟨fun _ hz ⟨_,hy⟩ => stable_reflect h hc hz hy,fun _ => stable_hit h hc⟩

end Chains
end ProfiniteFibres.Ordinary
