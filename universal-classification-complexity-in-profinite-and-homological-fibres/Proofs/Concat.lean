module

public import Proofs.Anchor

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {G D M : Type} [AddCommGroup M] {F : Mix D G M} {n : ℕ}

def join (p : G → D) (f : Raw D M) : Mix D G M := fun x y => f (x ++ y.map p)

lemma join_nil (p : G → D) (f : Raw D M) : join p f [] = res p f := rfl
lemma join_zero (p : G → D) : join p (0:Raw D M) = 0 := rfl
lemma join_empty (p : G → D) (f : Raw D M) : post (ev []) (join p f) = f := by
  funext x; change f (x++[]) = f x; simp
omit [AddCommGroup M] in
lemma join_head (p : G → D) (f : Raw D M) (x : D) : head x (join p f) =
    join p (head x f) := rfl
lemma head_T (F : Mix D G M) (x : D) : head x (T F) = F - T (head x F) := by
  rw [T_def,show head x (_+_) = _ from head_add _ _ _,head_d,sgn_head,
    show head x (v F) = v (head x F) from rfl,T_def]
  abel
lemma T_join (p : G → D) (f : Raw D M) : T (join p f) = join p (d f) := by
  funext x
  induction x generalizing f with
  | nil => rw [T_nil,join_nil,join_nil,res_d]
  | cons a x ih =>
    change head a (T (join p f)) x = head a (join p (d f)) x
    rw [head_T,join_head,join_head,head_d,Pi.sub_apply,ih]; rfl

def aloneLeft (f : Raw G M) : Mix D G M
  | [] => f
  | _::_ => 0
lemma aloneLeft_app (f : Raw G M) (x : List D) : aloneLeft f x =
    if x = [] then f else 0 := by cases x <;> simp [aloneLeft]
lemma bound_join {f : Raw D M} (h : Pure n f) (p : G → D) :
    VBound (n+1) (join p f) := by
  intro k hk; funext x y
  rw [trim_apply,crop,join,Pi.zero_apply,Pi.zero_apply]
  split
  · exact h _ (by simp only [List.length_append,List.length_map]; omega)
  rfl
lemma bound_alone {f : Raw G M} (h : Pure n f) :
    VBound (n+1) (aloneLeft f : Mix D G M) := by
  intro k hk; funext x y
  rw [trim_apply,crop,aloneLeft_app,Pi.zero_apply,Pi.zero_apply]
  split_ifs
  · exact h _ (by omega)
  all_goals rfl

variable [Group G] [Group D] {p : G →* D}
lemma equi_join {g : Raw D M} (hg : Invariant g) (p : G →* D) :
    Equi p (join p g) := by
  intro a; funext x y
  rw [diag_app,res_apply,join,join,List.map_map]
  simpa only [res_apply,List.map_append,List.map_map,Function.comp_def,map_mul] using
    congrFun (hg.eq (p a)) (x ++ y.map p)
lemma equi_alone {f : Raw G M} (hf : Invariant f) (p : G →* D) :
    Equi p (aloneLeft f) := by
  intro a; funext x; rw [diag_app]
  cases x with
  | nil => exact hf.eq _
  | cons a x => exact map_zero _
lemma Equi.left (h : Equi p F) : Invariant (F []) := fun a => h.atList a []
lemma Equi.right (h : Equi p F) (hp : Function.Surjective p) :
    Invariant (post (ev []) F) := by
  intro b; obtain ⟨a,rfl⟩ := hp b; funext l; exact congrFun (h.atList a l) []

lemma total_last (h : Equi p F) (ht : T F = 0) (hz : ∀ x, F x [] = 0)
    (n : ℕ) : Exact n (crop (n+1) (F [])) := by
  obtain ⟨X,hX,hx,hv⟩ := alone h ht hz (n+1)
  refine ⟨trim n X [],pure_crop _ _,(hX.trimmed _).left,?_,?_⟩
  · simp [trim_apply,crop,hx]
  change d _ = _
  rw [map_sub,sub_eq_zero] at hv
  change _ = trim (n+1) F []
  rw [hv,trim_apply,trim_apply,T_nil,crop_d]

end ProfiniteFibres.Ordinary
