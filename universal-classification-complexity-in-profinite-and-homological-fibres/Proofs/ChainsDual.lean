module

public import Proofs.ChainsLinear

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
namespace Chains
variable {G D R M : Type} [Group G] [Group D] [CommRing R] [AddCommGroup M] [Module R M]
  {n : ℕ} {p : G →* D}
open Finsupp

variable {f g : Raw G M} {z : C G R}

abbrev eval (R : Type) [CommRing R] [Module R M] (f : Raw G M) : C G R →ₗ[R] M :=
  linearCombination R f
omit [Group G] in
@[simp] lemma eval_at (f : Raw G M) (l : List G) : eval R f (single l 1) = f l := by
  simp [eval]
omit [Group G] in
lemma eval_sub : eval R (f-g) = eval R f - eval R g := by
  apply ext; intro l; simp
omit [Group G] in
lemma eval_zero : eval R (0:Raw G M) = 0 := by apply ext; intro l; simp
lemma eval_pre (p : G →* D) (f : Raw D M) :
    eval R (pre p f) = (eval R f).comp (push R p) := by
  apply ext; intro l; rw [eval_at,LinearMap.comp_apply,push_at,eval_at]; rfl

lemma eval_proj (L : C G R →ₗ[R] M) (n : ℕ) :
    eval R (post L.toAddMonoidHom (simplex R n)) = L.comp (proj R n) := by
  apply ext; intro l; rw [eval_at,LinearMap.comp_apply,proj_at]; rfl

lemma eval_d (hf : Pure (n+1) f) (hi : Invariant f) :
    eval R (d f) = (eval R f).comp (bd R (n+1)) := by
  apply ext; intro l; rw [eval_at,LinearMap.comp_apply,bd_at]
  have e := post_d (eval R f).toAddMonoidHom (simplex R n)
  rw [show post (eval R f).toAddMonoidHom _ = _ from on_simplex R hf hi] at e
  exact (congrFun e l).symm

lemma eval_bd (hf : Cycle n f) (y : C G R) : eval R f (bd R (n+1) y) = 0 := by
  have e := eval_d (R:=R) hf.1 hf.2.1
  rw [hf.eq,eval_zero] at e
  exact DFunLike.congr_fun e.symm y
lemma eval_exact (hf : Exact n f) (hz : Closed n z) : eval R f z = 0 := by
  obtain ⟨g,hg,hi,h₀,he⟩ := hf
  cases n with
  | zero =>
    have e : g = 0 := by
      funext l; cases l with
      | nil => exact h₀
      | cons a l => exact hg _ (by simp)
    rw [e,dx_zero] at he
    rw [← he,eval_zero]; rfl
  | succ n =>
    rw [← he,show dx g = d g from rfl,eval_d hg hi,LinearMap.comp_apply,hz.2,map_zero]

lemma dual_cycle (L : C G R →ₗ[R] M) (h : ∀ y, L (bd R (n+1) y) = 0) :
    Cycle n (post L.toAddMonoidHom (simplex R n)) := by
  refine ⟨post_pure _ (simplex_pure R n),post_inv _ (simplex_inv R n),?_⟩
  change d _ = _
  rw [← post_d]; funext l; rw [post_app,← bd_at]; exact h _

lemma dual_exact [Module.Injective ℤ M] (L : C G R →ₗ[R] M)
    (h : ∀ z, Closed n z → L z = 0) :
    Exact n (post L.toAddMonoidHom (simplex R n)) := by
  obtain ⟨u,hu⟩ := factor ((bd R n).restrictScalars ℤ)
    ((L.comp (proj R n)).restrictScalars ℤ) (fun x hx =>
      h _ ⟨DFunLike.congr_fun (proj_twice R n) x,(DFunLike.congr_fun (bd_proj R n) x).trans hx⟩)
  cases n with
  | zero =>
    have he : post L.toAddMonoidHom (simplex R 0) = 0 := by
      funext l
      have e : u (bd R 0 (single l 1)) = L (proj R 0 (single l 1)) := hu _
      rw [bd,LinearMap.zero_apply,map_zero,proj_at] at e
      exact e.symm
    rw [he]; exact Exact.zero
  | succ n =>
    refine ⟨post u.toAddMonoidHom (simplex R n),post_pure _ (simplex_pure R n),
      post_inv _ (simplex_inv R n),?_,?_⟩
    · rw [post_app,simplex_pure _ _ _ (by simp),map_zero]
    change d _ = _
    rw [← post_d]; funext l
    have e : u (bd R (n+1) (single l 1)) = L (proj R (n+1) (single l 1)) := hu _
    rw [bd_at,proj_at] at e
    exact e

end Chains
end ProfiniteFibres.Ordinary
