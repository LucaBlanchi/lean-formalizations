module

public import Proofs.Cube
public import Proofs.LatticePower

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
namespace Chains
variable {A G D M : Type} [CommGroup A] [Group G] [Group D] [AddCommGroup M]
  {n : ℕ} {f : Raw A M}

lemma action_exact (i : A →* G) (x : G) (m : ℕ) (hx : ∀ a, x*i a = i (a^m)*x)
    {g : Raw G M} (hg : Cycle n g) : Exact n (raised m (res i g) - res i g) := by
  let j := i.comp (powMonoidHom m)
  let t (a : A) := j a*x
  have he : t = (x*·) ∘ i := funext (fun a => (hx a).symm)
  refine Exact.symm ⟨K j t g,hg.1.step_down _ _,?_,rfl,?_⟩
  · intro b
    change res (b*·) (K j t g) = _
    have hs : t ∘ (b*·) = (j b * ·) ∘ t := by funext a; simp [t,mul_assoc]
    have hr : j ∘ (b*·) = (j b * ·) ∘ j := by funext a; simp
    rw [res_k,hs,hr,← k_res,hg.2.1.eq]
  have h := prism j t g
  rw [hg.eq,map_zero,add_zero,he,← res_res,hg.2.1.eq] at h
  rw [← he] at h
  unfold raised; rw [res_res]; exact h

lemma killed_cube (i : A →* G) (x : G) (m : ℕ) (hx : ∀ a, x*i a = i (a^m)*x)
    (hp : Power A (AddCircle (1:ℚ)) 4) (z : C A ℤ) (hz : Closed 4 z) :
    ∃ y, bd ℤ 5 y = (m^4 : ℕ) • push ℤ i z - push ℤ i z := by
  apply separate integral_cogen (LinearMap.range (bd ℤ 5)) _
  intro L hL
  let g := post L.toAddMonoidHom (simplex ℤ 4)
  have hg : Cycle 4 g := dual_cycle _ (fun y => hL _ ⟨y,rfl⟩)
  have he := (action_exact i x m hx hg).symm.trans ((hp _ _ (hg.restr i)).1 m)
  have hs : eval ℤ ((m^4 : ℕ) • res i g) = (m^4 : ℕ) • eval ℤ (res i g) := by
    apply ext; intro l; rw [eval_at,Pi.smul_apply,LinearMap.smul_apply,eval_at]
  have hb := eval_exact he hz
  rw [eval_sub,hs,LinearMap.sub_apply,LinearMap.smul_apply,show res i g = pre i g from rfl,
    eval_pre,LinearMap.comp_apply,eval_proj,LinearMap.comp_apply,(push_closed hz i).1] at hb
  rw [map_sub,map_nsmul]; exact (sub_eq_zero.mpr (sub_eq_zero.mp hb).symm)

end Chains
end ProfiniteFibres.Ordinary
