module

public import Proofs.CoeffBoundary
public import Proofs.Cogenerator

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
variable {G D E M N P : Type} [Group G] [Group D] [Group E]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] {ρ : Act G M} {θ : Act D M}
  {p : G →* D} {s : G →* E} {u : E →* D} {n : ℕ}

open Finsupp
variable {f : Raw G (M →+ N)} {z : Chains G M}

lemma eval_bd (hf : Cyc (MonoidHom.id G) (dual ρ N) n f) (y : Chains G M) :
    liftAddHom f (bd ρ (n+1) y) = 0 := by
  have he := lift_d hf.1
  rw [hf.eq,map_zero] at he
  exact DFunLike.congr_fun he.symm y

lemma eval_bound (hf : Bound (MonoidHom.id G) (dual ρ N) n f)
    (hz : Closed ρ n z) : liftAddHom f z = 0 := by
  obtain ⟨g,hg,rfl⟩ := hf
  cases n with
  | zero => rw [hg.vanish,dx_zero,map_zero]; rfl
  | succ n =>
    change liftAddHom (d g) _ = _
    rw [lift_d hg,AddMonoidHom.comp_apply,hz.2,map_zero]

lemma test_cycle (L : Chains G M →+ N) (h : ∀ y, L (bd ρ (n+1) y) = 0) :
    Cyc (MonoidHom.id G) (dual ρ N) n (post (applyL L) (simplex ρ n)) := by
  apply ((simplex_reg ρ n).map (apply_inter L)).cyc
  apply liftAddHom.injective
  rw [← post_d,lift_post,map_zero]
  exact AddMonoidHom.ext h

lemma test_bound [Module.Injective ℤ N] (L : Chains G M →+ N) (h : ∀ z, Closed ρ n z → L z = 0) :
    Bound (MonoidHom.id G) (dual ρ N) n (post (applyL L) (simplex ρ n)) := by
  obtain ⟨u,hu⟩ := factor (bd ρ n).toIntLinearMap
    (L.comp (project ρ n)).toIntLinearMap (fun x hx =>
      h _ ⟨DFunLike.congr_fun (project_idem ρ n) x,(DFunLike.congr_fun (bd_project ρ n) x).trans hx⟩)
  cases n with
  | zero =>
    refine ⟨0,Reg.zero,?_⟩
    rw [dx_zero]
    apply liftAddHom.injective
    rw [map_zero,lift_post]
    apply AddMonoidHom.ext
    intro x; exact (map_zero u).symm.trans (hu x)
  | succ n =>
    refine ⟨_,(simplex_reg ρ n).map (apply_inter u.toAddMonoidHom),?_⟩
    change d _ = _
    apply liftAddHom.injective
    rw [← post_d,lift_post,lift_post]
    exact AddMonoidHom.ext hu

lemma unpull (hp : Function.Surjective p) {f : Raw D (M →+ N)}
    (h : Reg p (dual (θ.comp p) N) n f) :
    Reg (MonoidHom.id D) (dual θ N) n f := by
  rw [dual_comp] at h
  refine ⟨h.1,?_,h.2.2⟩
  intro a; obtain ⟨b,rfl⟩ := hp a
  exact h.2.1 b

lemma from_base {f : Raw D (M →+ N)}
    (h : Reg (MonoidHom.id D) (dual θ N) n f) :
    Reg p (dual (θ.comp p) N) n f := by
  rw [dual_comp]; exact ⟨h.1,fun a => h.2.1 _,h.2.2⟩

end ProfiniteFibres.Ordinary.Twisted
