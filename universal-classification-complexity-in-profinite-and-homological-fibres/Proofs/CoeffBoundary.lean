module

public import Proofs.CoeffChains

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
variable {G D E M N P : Type} [Group G] [Group D] [Group E]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] {ρ : Act G M} {θ : Act D M}
  {p : G →* D} {s : G →* E} {u : E →* D} {n : ℕ}

open Finsupp
variable {f : Raw G (M →+ N)}

lemma lift_d (h : Reg (MonoidHom.id G) (dual ρ N) (n+1) f) :
    liftAddHom (d f) = (liftAddHom f).comp (bd ρ (n+1)) := by
  have he := post_d (applyL (liftAddHom f)) (simplex ρ n)
  rw [reg_simplex h] at he
  rw [← he,lift_post]; rfl

lemma bd_simplex (ρ : Act G M) (n : ℕ) :
    post (applyL (bd ρ (n+1))) (simplex ρ (n+1)) = d (simplex ρ n) :=
  reg_simplex (simplex_reg ρ n).der

lemma push_simplex (θ : Act D M) (p : G →* D) (n : ℕ) :
    post (applyL (push p)) (simplex (θ.comp p) n) = res p (simplex θ n) := by
  funext l
  rw [post_app,res_apply,simplex,simplex,List.length_map]
  split
  next hl =>
    apply AddMonoidHom.ext
    intro x
    change liftAddHom _ (single _ _) = single _ _
    rw [liftAddHom_apply_single,singleAddHom_apply]
    cases l with
    | nil => simp at hl
    | cons a l => simp [Ordinary.Chains.norm,List.map_map,Function.comp_def,leftMost]
  rw [map_zero]

lemma project_idem (ρ : Act G M) (n : ℕ) :
    (project ρ n).comp (project ρ n) = project ρ n := by
  unfold project; rw [← lift_post,reg_simplex (simplex_reg ρ n)]

lemma bd_project (ρ : Act G M) (n : ℕ) :
    (bd ρ n).comp (project ρ n) = bd ρ n := by
  cases n with
  | zero => rfl
  | succ n => unfold project; rw [← lift_post,bd_simplex]; rfl

lemma project_bd (ρ : Act G M) (n : ℕ) :
    (project ρ n).comp (bd ρ (n+1)) = bd ρ (n+1) := by
  unfold project; rw [← lift_d (simplex_reg ρ n)]; rfl

lemma bd_bd (ρ : Act G M) (n : ℕ) :
    (bd ρ n).comp (bd ρ (n+1)) = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    change (liftAddHom (d (simplex ρ n))).comp _ = _
    rw [← lift_d (simplex_reg ρ n).der,dd,map_zero]

lemma project_push (θ : Act D M) (p : G →* D) (n : ℕ) :
    (project θ n).comp (push p) = (push p).comp (project (θ.comp p) n) := by
  unfold project; rw [← lift_res,← lift_post,push_simplex]

lemma bd_push (θ : Act D M) (p : G →* D) (n : ℕ) :
    (bd θ n).comp (push p) = (push p).comp (bd (θ.comp p) n) := by
  cases n with
  | zero => rfl
  | succ n =>
    change (liftAddHom (d (simplex θ n))).comp _ = (push p).comp (liftAddHom (d (simplex _ _)))
    rw [← lift_res,← lift_post,post_d,push_simplex,res_d]

lemma push_closed (p : G →* D) {z : Chains G M} (h : Closed (θ.comp p) n z) :
    Closed θ n (push p z) :=
  ⟨(DFunLike.congr_fun (project_push θ p n) z).trans (congrArg (push p) h.1),
    (DFunLike.congr_fun (bd_push θ p n) z).trans (by rw [AddMonoidHom.comp_apply,h.2,map_zero])⟩

end ProfiniteFibres.Ordinary.Twisted
