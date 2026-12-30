module

public import Proofs.Cycles
public import Mathlib.Algebra.Module.NatInt

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
abbrev Mix (D G M : Type) := Raw D (Raw G M)

variable {D G M N : Type} [AddCommGroup M] [AddCommGroup N]

def post (u : M →+ N) : Raw D M →+ Raw D N :=
  ⟨⟨fun f => u ∘ f, funext fun _ => map_zero _⟩,fun _ _ => funext fun _ => map_add _ _ _⟩
lemma post_app (u : M →+ N) (f : Raw D M) (l : List D) : post u f l = u (f l) := rfl
lemma post_res (u : M →+ N) (f : Raw D M) (p : G → D) :
    post u (res p f) = res p (post u f) := rfl
lemma post_d (u : M →+ N) (f : Raw D M) : post u (d f) = d (post u f) := by
  funext l
  induction l generalizing f with
  | nil => exact map_zero u
  | cons x l ih =>
    rw [post_app,d_cons,d_cons,map_sub]
    exact congrArg (_ - ·) (ih _)
lemma post_k (u : M →+ N) (f : Raw D M) (p q : G → D) :
    post u (K p q f) = K p q (post u f) := by
  funext l
  induction l generalizing f with
  | nil => exact map_zero u
  | cons x l ih =>
    rw [post_app,k_cons,k_cons,map_sub]
    exact congrArg (_ - ·) (ih _)

def v : Mix D G M →+ Mix D G M := post d
lemma v_app (F : Mix D G M) (x : List D) : v F x = d (F x) := rfl
lemma vd (F : Mix D G M) : v (d F) = d (v F) := post_d _ _
lemma vv (F : Mix D G M) : v (v F) = 0 := funext fun _ => dd _
lemma vk (F : Mix D G M) (p q : D → D) : v (K p q F) = K p q (v F) := post_k _ _ _ _

def sgn : Raw D M →+ Raw D M :=
  ⟨⟨fun f l => (-1:ℤ)^l.length • f l, funext fun _ => smul_zero _⟩,
    fun f g => funext fun l => smul_add ((-1:ℤ)^l.length) (f l) (g l)⟩
lemma sgn_app (F : Raw D M) (x : List D) : sgn F x = (-1:ℤ)^x.length • F x := rfl
lemma sgn_head (F : Raw D M) (x : D) : head x (sgn F) = -sgn (head x F) := by
  funext l; simp [head,sgn_app,pow_succ]
lemma sgn_sgn (F : Raw D M) : sgn (sgn F) = F := by
  funext l; simp [sgn_app,← mul_zsmul,← mul_pow]
lemma sgn_res (F : Raw D M) (p : G → D) : sgn (res p F) = res p (sgn F) := by
  funext l; simp [sgn_app,res_apply]
lemma sgn_post (u : M →+ N) (F : Raw D M) : post u (sgn F) = sgn (post u F) := by
  funext l; simp [post_app,sgn_app]
lemma sgn_v (F : Mix D G M) : v (sgn F) = sgn (v F) := sgn_post _ _
lemma sgn_d (F : Raw D M) : d (sgn F) = -sgn (d F) := by
  funext l
  induction l generalizing F with
  | nil => simp [sgn_app]
  | cons x l ih =>
    change head x (d (sgn F)) l = -head x (sgn (d F)) l
    rw [head_d,sgn_head,sgn_head,head_d,map_neg,map_sub,
      Pi.sub_apply,Pi.neg_apply,ih,Pi.neg_apply,Pi.neg_apply,Pi.sub_apply]
    abel

def T : Mix D G M →+ Mix D G M := d + sgn.comp v
lemma T_def (F : Mix D G M) : T F = d F + sgn (v F) := rfl
lemma TT (F : Mix D G M) : T (T F) = 0 := by
  rw [T_def,T_def,map_add,dd,zero_add,sgn_d,map_add,vd,sgn_v,vv,map_zero,
    add_zero,neg_add_cancel]
lemma T_nil (F : Mix D G M) : T F [] = d (F []) := by
  simp [T_def,sgn_app,v_app]
lemma T_nil' (F : Mix D G M) (x : List D) : T F x [] = d F x [] := by
  simp [T_def,sgn_app,v_app]

end ProfiniteFibres.Ordinary
