module

public import Proofs.Chains

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
namespace Chains
variable {G D R M : Type} [Group G] [Group D] [CommRing R] [AddCommGroup M] [Module R M]
  {n : ℕ} {p : G →* D}
open Finsupp

lemma ext {X : Type} {f g : (X →₀ R) →ₗ[R] M}
    (h : ∀ l, f (single l 1) = g (single l 1)) : f = g := by
  apply Finsupp.lhom_ext'
  intro l
  ext
  exact h l

lemma post_pure {X Y : Type} [AddCommGroup X] (q : X →+ M)
    {f : Raw Y X} (h : Pure n f) : Pure n (post q f) := by
  intro l hl; rw [post_app,h _ hl,map_zero]
lemma post_inv {X : Type} [AddCommGroup X] (q : X →+ M)
    {f : Raw G X} (h : Invariant f) : Invariant (post q f) := by
  intro a
  change res (a * ·) (post q f) = _
  rw [← post_res,h.eq]

variable (R) (p : G →* D) (n : ℕ)

@[simp] lemma proj_at (l : List G) : proj R n (single l 1) = simplex R n l := by
  simp [proj]
@[simp] lemma bd_at (l : List G) : bd R (n+1) (single l 1) = d (simplex R n) l := by
  change linearCombination R (d (simplex R n)) _ = _
  rw [linearCombination_single,one_smul]
@[simp] lemma push_at (l : List G) : push R p (single l 1) = single (l.map p) 1 := by
  simp [push]

lemma proj_simplex : post (proj R n).toAddMonoidHom (simplex (G:=G) R n) = simplex R n :=
  on_simplex R (simplex_pure R n) (simplex_inv R n)
lemma bd_simplex : post (bd R (n+1)).toAddMonoidHom (simplex (G:=G) R (n+1)) =
    d (simplex R n) := on_simplex R (simplex_pure R n).d (simplex_inv R n).der
lemma push_simplex : post (push R p).toAddMonoidHom (simplex R n) =
    res p (simplex R n) := by
  funext l
  rw [post_app,res_apply,simplex,simplex,crop,crop,List.length_map]
  split
  · rw [LinearMap.toAddMonoidHom_coe,push_at]
    cases l with
    | nil => rfl
    | cons a l => simp [norm,List.map_map,Function.comp_def]
  rw [map_zero]

lemma proj_twice : (proj (G:=G) R n).comp (proj R n) = proj R n := by
  apply ext
  intro l; rw [LinearMap.comp_apply,proj_at]
  exact congrFun (proj_simplex R n) l
lemma bd_proj : (bd (G:=G) R n).comp (proj R n) = bd R n := by
  cases n with
  | zero => rfl
  | succ n =>
    apply ext
    intro l; rw [LinearMap.comp_apply,proj_at,bd_at]
    exact congrFun (bd_simplex R n) l
lemma proj_bd : (proj (G:=G) R n).comp (bd R (n+1)) = bd R (n+1) := by
  apply ext
  intro l; rw [LinearMap.comp_apply,bd_at]
  exact congrFun ((post_d _ _).trans (congrArg d (proj_simplex R n))) l
lemma bd_bd : (bd (G:=G) R n).comp (bd R (n+1)) = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    apply ext
    intro l; rw [LinearMap.comp_apply,bd_at]
    exact congrFun ((post_d _ _).trans ((congrArg d (bd_simplex R n)).trans (dd _))) l
lemma proj_push : (proj R n).comp (push R p) = (push R p).comp (proj R n) := by
  apply ext
  intro l; rw [LinearMap.comp_apply,LinearMap.comp_apply,push_at,proj_at,proj_at]
  exact (congrFun (push_simplex R p n) l).symm
lemma bd_push : (bd R n).comp (push R p) = (push R p).comp (bd R n) := by
  cases n with
  | zero => rfl
  | succ n =>
    apply ext
    intro l; rw [LinearMap.comp_apply,LinearMap.comp_apply,push_at,bd_at,bd_at]
    have e' := post_d (push R p).toAddMonoidHom (simplex R n)
    rw [push_simplex,← res_d] at e'
    exact (congrFun e' l).symm

end Chains
end ProfiniteFibres.Ordinary
