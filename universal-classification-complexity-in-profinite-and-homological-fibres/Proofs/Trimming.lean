module

public import Proofs.Columns

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {G D M : Type} [AddCommGroup M]
  {F H : Mix D G M} {n : ℕ}

def cut {X N : Type} [AddCommGroup N] (n : ℕ) : Raw X N →+ Raw X N :=
  ⟨⟨crop n,by funext l; simp [crop]⟩,by
    intro f g; funext l; simp only [crop,Pi.add_apply]; split <;> simp⟩
lemma cut_apply {X N : Type} [AddCommGroup N] (n : ℕ) (f : Raw X N) :
    cut n f = crop n f := rfl
def trim (n : ℕ) : Mix D G M →+ Mix D G M := post (cut n)
lemma trim_apply (n : ℕ) (F : Mix D G M) (l : List D) : trim n F l = crop n (F l) := rfl
lemma trim_sign (n : ℕ) (F : Mix D G M) : trim n (sgn F) = sgn (trim n F) := sgn_post _ _
lemma trim_d (n : ℕ) (F : Mix D G M) : trim n (d F) = d (trim n F) := post_d _ _
lemma trim_v (n : ℕ) (F : Mix D G M) : trim (n+1) (v F) = v (trim n F) :=
  funext fun _ => (crop_d _ _).symm
lemma trim_v_zero (F : Mix D G M) : trim 0 (v F) = 0 := by
  funext x y; cases y <;> simp [trim_apply,crop,v_app]
lemma trim_nil (n : ℕ) (h : F [] = 0) : trim n F [] = 0 := by
  rw [trim_apply,h]; funext l; simp [crop]
variable [Group G] [Group D] {p : G →* D}
lemma Equi.trimmed (n : ℕ) (h : Equi p F) : Equi p (trim n F) := by
  intro a; funext x y
  rw [diag_app,res_apply,trim_apply,trim_apply,crop,crop,List.length_map,
    ← res_apply (a * ·) (F _) y,h.atList]

def VBound (n : ℕ) (F : Mix D G M) := ∀ k, n ≤ k → trim k F = 0

omit [Group G] [Group D] in
lemma VBound.top (h : VBound (n+1) F) (ht : T F = 0) : v (trim n F) = 0 := by
  have he := congrArg (trim (n+1)) ht
  rw [T_def,map_add,trim_d,h _ le_rfl,map_zero,zero_add,trim_sign,trim_v,map_zero] at he
  rw [← sgn_sgn (v _),he,map_zero]
lemma VBound.column (h : VBound (n+2) F) (ht : T F = 0)
    (hi : Equi p F) (hz : F [] = 0) : Column p n (trim (n+1) F) :=
  ⟨hi.trimmed _,trim_nil _ hz,fun x =>
    ⟨pure_crop _ _,(hi.trimmed _).ker x,congrFun (h.top ht) x⟩⟩
omit [Group G] [Group D] in
lemma VBound.edge (n : ℕ) (ht : T F = 0) : d (trim (n+1) F) = v (-sgn (trim n F)) := by
  have he := congrArg (trim (n+1)) ht
  rw [T_def,map_add,trim_d,trim_sign,trim_v,map_zero] at he
  rw [map_neg,sgn_v,eq_neg_of_add_eq_zero_left he]
omit [Group D] in
lemma VBound.vanish (h : VBound 1 F) (ht : T F = 0) : F = 0 := by
  funext x y
  cases y with
  | nil =>
    have e := congrFun (congrFun (h.top ht) x) [1]
    simpa [v_app,d_cons,trim_apply,crop] using e
  | cons a y =>
    have e := congrFun (congrFun (h (y.length+1) (by omega)) x) (a::y)
    simpa [trim_apply,crop] using e

end ProfiniteFibres.Ordinary
