module

public import Proofs.CoeffTest

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
variable {G D E M N P : Type} [Group G] [Group D] [Group E]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] {ρ : Act G M} {θ : Act D M}
  {p : G →* D} {s : G →* E} {u : E →* D} {n : ℕ}

open Finsupp

def cycles (ρ : Act G M) (n : ℕ) : Submodule ℤ (Chains G M) where
  carrier := {z | Closed ρ n z}
  zero_mem' := ⟨map_zero _,map_zero _⟩
  add_mem' {x y} hx hy :=
    ⟨by rw [map_add,hx.1,hy.1],by rw [map_add,hx.2,hy.2,zero_add]⟩
  smul_mem' r x hx := ⟨by rw [map_zsmul,hx.1],by rw [map_zsmul,hx.2,smul_zero]⟩

variable (hp : Function.Surjective p) (hu : Refines p s u)
  (hc : Stable p s u (dual (θ.comp p) Circle))

include hp hc in
lemma stable_reflect {z : Chains G M} (hz : Closed (θ.comp p) n z)
    {y : Chains D M} (hy : bd θ (n+1) y = push p z) : ∃ t, bd (θ.comp p) (n+1) t = z := by
  apply Ordinary.Chains.separate Ordinary.Chains.integral_cogen
    (LinearMap.range (bd (θ.comp p) (n+1)).toIntLinearMap) z
  intro L hL
  obtain ⟨b,hb,he⟩ := (hc n).1 _ (test_cycle (n:=n) L.toAddMonoidHom (fun t => hL _ ⟨t,rfl⟩))
  have ee := eval_bound he hz
  change liftAddHom (_ - res p b) z = 0 at ee
  rw [map_sub,lift_res,lift_post,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply,show liftAddHom (simplex (θ.comp p) n) z = z from hz.1,
    ← hy,eval_bd ⟨unpull hp hb.1,hb.2⟩,sub_zero] at ee
  exact ee

include hu hc in
lemma stable_hit {w : Chains E M} (hw : Closed (θ.comp u) n w) :
    ∃ (z : Chains G M) (y : Chains D M), Closed (θ.comp p) n z ∧ bd θ (n+1) y = push u w - push p z := by
  have : Module.Injective ℤ Circle := (Module.Baer.of_divisible _).injective
  let S := (cycles (θ.comp p) n).map (push p).toIntLinearMap ⊔
    LinearMap.range (bd θ (n+1)).toIntLinearMap
  have e : push u w ∈ S := by
    apply Ordinary.Chains.separate Ordinary.Chains.integral_cogen
    intro L hL
    have hl := test_cycle (ρ:=θ) (n:=n) L.toAddMonoidHom
      (fun t => hL _ ((show LinearMap.range (bd θ (n+1)).toIntLinearMap ≤ S from le_sup_right) ⟨t,rfl⟩))
    have hh := test_bound (ρ:=θ.comp p) (n:=n) (L.toAddMonoidHom.comp (push p)) (fun z hz =>
      hL _ ((show (cycles (θ.comp p) n).map (push p).toIntLinearMap ≤ S from le_sup_left) ⟨z,hz,rfl⟩))
    have he : pre p (post (applyL L.toAddMonoidHom) (simplex θ n)) =
        post (applyL (L.toAddMonoidHom.comp (push p))) (simplex (θ.comp p) n) := by
      change res p (post (applyL L.toAddMonoidHom) (simplex θ n)) = _
      rw [← post_res,← push_simplex]; rfl
    obtain ⟨b,hb,hb'⟩ := ((hc n).2 _ ⟨from_base hl.1,hl.2⟩).mp (he.symm ▸ hh)
    have hθ : θ.comp p = (θ.comp u).comp s := MonoidHom.ext (fun x => congrArg θ (hu.agree x).symm)
    rw [hθ] at hb
    have ht := eval_bound ⟨b,unpull hu.onto hb,hb'⟩ hw
    change liftAddHom (res u _) w = 0 at ht
    rw [lift_res,AddMonoidHom.comp_apply,lift_post,AddMonoidHom.comp_apply,
      show liftAddHom (simplex θ n) (push u w) = push u w from (push_closed u hw).1] at ht
    exact ht
  obtain ⟨_,⟨z,hz,rfl⟩,_,⟨y,rfl⟩,he⟩ := Submodule.mem_sup.mp e
  exact ⟨z,y,hz,by rw [← he]; exact (add_sub_cancel_left _ _).symm⟩

include hp hu hc in
theorem duality : StableChains p u θ :=
  fun _ => ⟨fun _ => push_closed _,fun y => (DFunLike.congr_fun (bd_push θ p _) y).symm,
    fun _ hz ⟨_,hy⟩ => stable_reflect hp hc hz hy,fun _ => stable_hit hu hc⟩

end ProfiniteFibres.Ordinary.Twisted
