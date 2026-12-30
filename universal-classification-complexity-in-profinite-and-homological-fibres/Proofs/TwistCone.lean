module

public import Proofs.TwistAnchor
public import Proofs.ProCone

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
variable {G D E M N : Type} [Group G] [Group D] [Group E]
  [AddCommGroup M] [AddCommGroup N] {ρ : Act G M} {σ : Act G N}
  {p : G →* D} {q : G →* E} {u : E →* D} {F H : Mix D G M} {n : ℕ}

def Cov (p : G →* D) (ρ : Act G M) (g : Raw D M) :=
  ∀ a l, pre (p a * ·) g l = ρ a (g l)

lemma equi_join {g : Raw D M} (hg : Cov p ρ g) :
    Diagonal p ρ (join p g) := by
  intro a; funext x y
  rw [diag_app,res_apply,join,post_app,post_app,join]
  simpa only [pre,List.map_append,List.map_map,Function.comp_def,map_mul] using!
    hg a (x ++ y.map p)
lemma equi_alone {f : Raw G M} (hf : Cov (MonoidHom.id G) ρ f) (p : G →* D) :
    Diagonal p ρ (aloneLeft f) := by
  intro a; funext x; rw [diag_app,post_app]
  cases x with
  | nil => exact funext (hf a)
  | cons a x => rw [List.map_cons,aloneLeft,aloneLeft,map_zero,map_zero]
lemma Diagonal.right (h : Diagonal p ρ F) : Cov p ρ (post (ev []) F) :=
  fun a l => congrFun (h.val a l) []
lemma Cov.crop {g : Raw D M} (hg : Cov p ρ g) (n : ℕ) : Cov p ρ (crop n g) := by
  intro a l
  simp only [pre,Ordinary.crop,List.length_map,show g (l.map (p a * ·)) = _ from hg a l]
  split <;> simp
def ConeStep (p : G →* D) (q : G →* E) (u : E →* D) (ρ : Act G M) :=
  ∀ n : ℕ, ∀ (f : Raw G M) (g : Raw D M), Reg (MonoidHom.id G) ρ n f → Cyc p ρ n g → d f = res p g →
    ∃ (a : Raw G M) (b : Raw E M),
      Reg (MonoidHom.id G) ρ (n-1) a ∧ Reg q ρ n b ∧ d b = res u g ∧ d a = f - res q b

lemma Ladder.fill (s : Ladder ρ 5 p q u) {f : Raw G M} {g : Raw D M} (hf : Pure n f) (hi : Cov (MonoidHom.id G) ρ f)
    (hg : Cyc p ρ n g) (he : d f = res p g) :
    ∃ X : Mix E G M, Diagonal q ρ X ∧ X [] = f ∧ T X = join q (res u g) := by
  let L : Mix D G M := aloneLeft f
  have hb : VBound (n+1+1) (join p g - T L) := by
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      have hL : VBound (n+1) L := bound_alone hf
      rw [map_sub,bound_join hg.1.1 _ _ hk,T_def,map_add,trim_d,trim_sign,trim_v,
        hL _ (by omega),hL _ (by omega),map_zero,map_zero,map_zero,add_zero,sub_zero]
  have hc : T (join p g - T L) = 0 := by
    rw [map_sub,T_join,hg.eq,join_zero,TT,sub_zero]
  obtain ⟨Y,hY,hy,hy'⟩ := climb_all (n+1) s (by omega) hb hc
    ((equi_join (p:=p) (ρ:=ρ) hg.1.2.1).sub (equi_alone hi _).tot) (by
      rw [Pi.sub_apply,join_nil,T_nil,show L [] = f from rfl,he,sub_self])

  refine ⟨Y+res u L,hY.add (refine_diagonal s.refines (equi_alone hi _)),by
    rw [Pi.add_apply,hy,zero_add]; rfl,?_⟩
  rw [map_add,hy',map_sub,total_res,sub_add_cancel,join_lower s.refines]

lemma Ladder.cone (s : Ladder ρ 5 p q u) : ConeStep p q u ρ := by
  intro n f g hf hg he
  obtain ⟨X,hX,hx,hx'⟩ := s.fill hf.1 hf.2.1 hg he
  let b := post (ev []) X
  have hc : d b = res u g := by unfold b; rw [← post_empty,hx',join_empty]
  have hi := hX.right
  have hr : Reg q ρ n (crop n b) := ⟨pure_crop _ _,hi.crop _,by
    simp [crop,b,post_app,hx,show ev [] f = 0 from hf.2.2]⟩
  have hd : d (crop n b) = res u g := by rw [crop_d,hc,crop_self (hg.1.1.res _)]
  cases n with
  | zero =>
    exact ⟨0,_,Reg.zero,hr,hd,by rw [hr.vanish,hf.vanish,map_zero,map_zero,sub_zero]⟩
  | succ n =>
    have e := total_last (hX.sub (equi_join hi))
      (by rw [map_sub,hx',T_join,hc,sub_self])
      (by intro x; exact (congrFun (congrArg (fun v => b - v) (join_empty q b)) x).trans (congrFun (sub_self b) x)) n
    rw [Pi.sub_apply,hx,join_nil] at e
    obtain ⟨a,ha,ea⟩ := e
    refine ⟨a,_,ha,hr,hd,?_⟩
    rw [show d a = _ from ea]
    change cut (n+1) _ = _
    rw [map_sub,cut_apply _ f,crop_self hf.1]
    funext l; simp [res_apply,cut_apply,crop,b]


end ProfiniteFibres.Ordinary.Twisted
