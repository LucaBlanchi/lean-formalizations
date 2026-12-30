module

public import Proofs.TwistAdvance
public import Proofs.Ladder

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
variable {G D E M N : Type} [Group G] [Group D] [Group E]
  [AddCommGroup M] [AddCommGroup N] {ρ : Act G M} {σ : Act G N}
  {p : G →* D} {q : G →* E} {u : E →* D} {F H : Mix D G M} {n : ℕ}

variable {m : ℕ}

lemma Diagonal.trimmed (n : ℕ) (h : Diagonal p ρ F) : Diagonal p ρ (trim n F) := by
  intro a; funext x y
  rw [diag_app,res_apply,trim_apply,crop,List.length_map,
    ← res_apply (a * ·) (F _) y,h.val,post_app,post_app,post_app,trim_apply,crop]
  split <;> simp

lemma top_row (h : VBound (n+2) F) (ht : T F = 0)
    (t : Triv p ρ) (hi : Diagonal p ρ F) (hz : F [] = 0) : Row p ρ n (trim (n+1) F) :=
  ⟨hi.trimmed _,trim_nil _ hz,fun x =>
    ⟨pure_crop _ _,(hi.trimmed _).ker t x,congrFun (h.top ht) x⟩⟩

structure Rung (p : G →* D) (q : G →* E) (u : E →* D) (ρ : Act G M) : Prop
    extends Refines p q u where
  triv : Triv p ρ
  surj : Function.Surjective p
  low : ∀ n : ℕ, n ≤ 4 → Step p q u ρ n
  high : ∀ n : ℕ, 4 < n → Step p p (MonoidHom.id D) ρ n

def Ladder {G : Type} [Group G] (ρ : Act G M) :
    ℕ → ∀ {D E : Type} [Group D] [Group E], (G →* D) → (G →* E) → (E →* D) → Prop
  | 0, _, _, _, _, p, q, u => Refines p q u
  | k+1, _, E, _, _, p, q, u =>
      ∃ (R : Type) (_ : Group R) (s : G →* R) (v : R →* _) (w : E →* R),
        u = v.comp w ∧ Rung p s v ρ ∧ Ladder ρ k s q w

lemma Ladder.refines (h : Ladder ρ m p q u) : Refines p q u := by
  induction m generalizing D with
  | zero => exact h
  | succ m ih =>
    obtain ⟨_,_,_,_,_,rfl,h,k⟩ := h
    exact h.toRefines.comp (ih k)

lemma peel (t : Triv p ρ) (hs : Step p q u ρ n)
    (hb : VBound (n+2) F) (ht : T F = 0) (hi : Diagonal p ρ F) (hz : F [] = 0) :
    ∃ X, Diagonal q ρ X ∧ X [] = 0 ∧ VBound (n+1) (res u F - T X) := by
  obtain ⟨Z,Y,hZ,z0,hv,hY,y0,he⟩ :=
    hs _ _ (top_row hb ht t hi hz) (hi.trimmed n).sign.neg (VBound.edge n ht)
  let L := trim (n+1) Z + sgn (trim n Y)
  have hL : Diagonal q ρ L := (hZ.trimmed _).add (hY.trimmed _).sign
  exact ⟨L,hL,by simp [L,sgn_app,trim_nil _ z0,trim_nil _ y0],
    subtract_top (bound_res u hb) hv he⟩

lemma climb (t : Triv p ρ) {R : Type} [Group R] {s : G →* R} {v : R →* E}
    (h : Refines p q u) (k : Refines q s v) (hs : Step p q u ρ n)
    (hb : VBound (n+2) F) (ht : T F = 0) (hi : Diagonal p ρ F) (hz : F [] = 0)
    (ih : ∀ {B : Mix E G M}, VBound (n+1) B → T B = 0 → Diagonal q ρ B → B [] = 0 →
      ∃ X, Diagonal s ρ X ∧ X [] = 0 ∧ T X = res v B) :
    ∃ X, Diagonal s ρ X ∧ X [] = 0 ∧ T X = res (u.comp v) F := by
  obtain ⟨L,hL,e,hb'⟩ := peel t hs hb ht hi hz
  obtain ⟨X,hX,x0,hx⟩ := ih hb' (by rw [map_sub,TT,← total_res,ht,map_zero,sub_zero])
    ((refine_diagonal h hi).sub hL.tot) (by rw [Pi.sub_apply,res_apply,List.map_nil,hz,T_nil,e,map_zero,sub_zero])
  refine ⟨X+res v L,hX.add (refine_diagonal k hL),by simp [res_apply,e,x0],?_⟩
  rw [map_add,hx,map_sub,total_res,sub_add_cancel,res_res]; rfl

lemma climb_all (n : ℕ) (h : Ladder ρ m p q u) (hn : min n 5 ≤ m)
    (hb : VBound (n+1) F) (ht : T F = 0) (hi : Diagonal p ρ F) (hz : F [] = 0) :
    ∃ X, Diagonal q ρ X ∧ X [] = 0 ∧ T X = res u F := by
  induction n generalizing m D with
  | zero => exact ⟨0,Diagonal.zero,rfl,by rw [hb.vanish ht,map_zero,map_zero]⟩
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hr := h.refines
      unfold Ladder at h
      obtain ⟨R,_,s,a,b,rfl,r,k⟩ := h
      by_cases hl : n ≤ 4
      · exact climb r.triv r.toRefines k.refines (r.low n hl) hb ht hi hz (ih k (by omega))
      have hp := r.surj
      have h' : Ladder ρ (m+1) p q (a.comp b) := ⟨R,_,s,a,b,rfl,r,k⟩
      exact climb r.triv (p:=p) (q:=p) (u:=MonoidHom.id D) (v:=a.comp b) (Refines.identity hp) hr (r.high n (Nat.lt_of_not_ge hl)) hb ht hi hz (ih (m:=m+1) h' (by omega))


end ProfiniteFibres.Ordinary.Twisted
