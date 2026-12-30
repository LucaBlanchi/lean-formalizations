module

public import Proofs.Advance

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {G D E M : Type} [Group G] [Group D] [Group E] [AddCommGroup M]
  {p : G →* D} {q : G →* E} {u : E →* D} {F H : Mix D G M} {n : ℕ}

variable {m : ℕ}

structure Rung (p : G →* D) (q : G →* E) (u : E →* D) (M : Type) [AddCommGroup M] : Prop
    extends Refines p q u where
  surj : Function.Surjective p
  low : ∀ n : ℕ, n ≤ 4 → LiftStep p q u M n
  high : ∀ n : ℕ, 4 < n → LiftStep p p (MonoidHom.id D) M n

def Ladder {G : Type} [Group G] (M : Type) [AddCommGroup M] :
    ℕ → ∀ {D E : Type} [Group D] [Group E], (G →* D) → (G →* E) → (E →* D) → Prop
  | 0, _, _, _, _, p, q, u => Refines p q u
  | k+1, _, E, _, _, p, q, u =>
      ∃ (R : Type) (_ : Group R) (s : G →* R) (v : R →* _) (w : E →* R),
        u = v.comp w ∧ Rung p s v M ∧ Ladder M k s q w

lemma Refines.comp {R : Type} [Group R] {s : G →* R} {v : R →* E}
    (h : Refines p q u) (k : Refines q s v) : Refines p s (u.comp v) :=
  ⟨k.onto,fun a => by rw [MonoidHom.comp_apply,k.agree,h.agree]⟩

lemma Ladder.refines (h : Ladder M m p q u) : Refines p q u := by
  induction m generalizing D with
  | zero => exact h
  | succ m ih =>
    obtain ⟨_,_,_,_,_,rfl,h,k⟩ := h
    exact h.toRefines.comp (ih k)

lemma peel (hs : LiftStep p q u M n)
    (hb : VBound (n+2) F) (ht : T F = 0) (hi : Equi p F) (hz : F [] = 0) :
    ∃ X, Equi q X ∧ X [] = 0 ∧ VBound (n+1) (res u F - T X) := by
  obtain ⟨Z,Y,hZ,z0,hv,hY,y0,he⟩ :=
    hs _ _ (hb.column ht hi hz) (hi.trimmed n).sign.neg (VBound.edge n ht)
  let L := trim (n+1) Z + sgn (trim n Y)
  have hL : Equi q L := (hZ.trimmed _).add (hY.trimmed _).sign
  exact ⟨L,hL,by simp [L,sgn_app,trim_nil _ z0,trim_nil _ y0],
    subtract_top (bound_res u hb) hv he⟩

lemma climb {R : Type} [Group R] {s : G →* R} {v : R →* E}
    (h : Refines p q u) (k : Refines q s v) (hs : LiftStep p q u M n)
    (hb : VBound (n+2) F) (ht : T F = 0) (hi : Equi p F) (hz : F [] = 0)
    (ih : ∀ {B : Mix E G M}, VBound (n+1) B → T B = 0 → Equi q B → B [] = 0 →
      ∃ X, Equi s X ∧ X [] = 0 ∧ T X = res v B) :
    ∃ X, Equi s X ∧ X [] = 0 ∧ T X = res (u.comp v) F := by
  obtain ⟨L,hL,e,hb'⟩ := peel hs hb ht hi hz
  obtain ⟨X,hX,x0,hx⟩ := ih hb' (by rw [map_sub,TT,← total_res,ht,map_zero,sub_zero])
    ((h.equi hi).sub hL.tot) (by rw [Pi.sub_apply,res_apply,List.map_nil,hz,T_nil,e,map_zero,sub_zero])
  refine ⟨X+res v L,hX.add (k.equi hL),by simp [res_apply,e,x0],?_⟩
  rw [map_add,hx,map_sub,total_res,sub_add_cancel,res_res]; rfl

lemma climb_all (n : ℕ) (h : Ladder M m p q u) (hn : min n 5 ≤ m)
    (hb : VBound (n+1) F) (ht : T F = 0) (hi : Equi p F) (hz : F [] = 0) :
    ∃ X, Equi q X ∧ X [] = 0 ∧ T X = res u F := by
  induction n generalizing m D with
  | zero => exact ⟨0,Equi.zero,rfl,by rw [hb.vanish ht,map_zero,map_zero]⟩
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hr := h.refines
      unfold Ladder at h
      obtain ⟨R,_,s,a,b,rfl,r,k⟩ := h
      by_cases hl : n ≤ 4
      · exact climb r.toRefines k.refines (r.low n hl) hb ht hi hz (ih k (by omega))
      have hp := r.surj
      have h' : Ladder M (m+1) p q (a.comp b) := ⟨R,_,s,a,b,rfl,r,k⟩
      exact climb (p:=p) (q:=p) (u:=MonoidHom.id D) (v:=a.comp b) (Refines.identity hp) hr (r.high n (Nat.lt_of_not_ge hl)) hb ht hi hz (ih (m:=m+1) h' (by omega))

end ProfiniteFibres.Ordinary
