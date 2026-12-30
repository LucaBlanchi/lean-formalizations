module

public import Proofs.ChainsDual
public import Proofs.OrdinaryComparison
public import Proofs.Cogenerator

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
namespace Chains
variable {G D R M : Type} [Group G] [Group D] [CommRing R] [AddCommGroup M] [Module R M]
  {n : ℕ} {p : G →* D}
open Finsupp

variable {f g : Raw G M} {z : C G R}

def cycles (G R : Type) [Group G] [CommRing R] (n : ℕ) : Submodule R (C G R) where
  carrier := {z | Closed n z}
  zero_mem' := ⟨map_zero _,map_zero _⟩
  add_mem' {x y} hx hy :=
    ⟨by rw [map_add,hx.1,hy.1],by rw [map_add,hx.2,hy.2,zero_add]⟩
  smul_mem' r x hx := ⟨by rw [map_smul,hx.1],by rw [map_smul,hx.2,smul_zero]⟩

lemma push_closed (hz : Closed n z) (p : G →* D) : Closed n (push R p z) :=
  ⟨(DFunLike.congr_fun (proj_push R p n) z).trans (congrArg (push R p) hz.1),
    (DFunLike.congr_fun (bd_push R p n) z).trans (by
      rw [LinearMap.comp_apply,hz.2,map_zero])⟩

variable (h : Cogenerates R M) (hc : OrdinaryComparison p M)
include h hc

lemma reflect_boundary (hz : Closed n z) {y : C D R} (hy : bd R (n+1) y = push R p z) :
    ∃ t, bd R (n+1) t = z := by
  apply separate h (LinearMap.range (bd R (n+1))) z
  intro L hL
  obtain ⟨b,hb,he⟩ := (hc n).1 _ (dual_cycle (n:=n) L (fun t => hL _ ⟨t,rfl⟩))
  have ee := eval_exact he hz
  rw [eval_sub,eval_pre,eval_proj,LinearMap.sub_apply,LinearMap.comp_apply,
    LinearMap.comp_apply,hz.1,← hy,eval_bd hb,sub_zero] at ee
  exact ee

variable [Module.Injective ℤ M]
lemma hit_cycle {w : C D R} (hw : Closed n w) :
    ∃ (z : C G R) (y : C D R), Closed n z ∧ bd R (n+1) y = w - push R p z := by
  let S := (cycles G R n).map (push R p) ⊔ LinearMap.range (bd R (G:=D) (n+1))
  have e : w ∈ S := by
    apply separate h
    intro L hL
    have hu := dual_cycle (n:=n) L (fun t => hL _ ((show LinearMap.range (bd R (G:=D) (n+1)) ≤ S from le_sup_right) ⟨t,rfl⟩))
    have hh := dual_exact (n:=n) (L.comp (push R p)) (fun z hz =>
      hL _ ((show (cycles G R n).map (push R p) ≤ S from le_sup_left) ⟨z,hz,rfl⟩))
    have he : pre p (post L.toAddMonoidHom (simplex R n)) =
        post (L.comp (push R p)).toAddMonoidHom (simplex R n) := by
      change res p (post L.toAddMonoidHom (simplex R n)) = _
      rw [← post_res,← push_simplex]; rfl
    have ht := eval_exact ((hc n).2 _ hu (he.symm ▸ hh)) hw
    rw [eval_proj,LinearMap.comp_apply,hw.1] at ht
    exact ht
  obtain ⟨_,⟨z,hz,rfl⟩,_,⟨y,rfl⟩,he⟩ := Submodule.mem_sup.mp e
  exact ⟨z,y,hz,by rw [← he,add_sub_cancel_left]⟩

theorem duality : HomologyComparison p R := by
  intro n
  exact ⟨fun _ hz => push_closed hz p,fun y => (DFunLike.congr_fun
    (bd_push R p (n+1)) y).symm,fun _ hz ⟨_,hy⟩ => reflect_boundary h hc hz hy,
    fun _ => hit_cycle h hc⟩

end Chains
end ProfiniteFibres.Ordinary
