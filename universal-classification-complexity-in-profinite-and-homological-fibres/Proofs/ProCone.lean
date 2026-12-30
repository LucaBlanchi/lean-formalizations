module

public import Proofs.Ladder
public import Proofs.Apex

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {G D E M : Type} [Group G] [Group D] [Group E] [AddCommGroup M]
  {p : G →* D} {q : G →* E} {u : E →* D} {F H : Mix D G M} {n : ℕ}

def ConeStep (p : G →* D) (q : G →* E) (u : E →* D) (M : Type) [AddCommGroup M] :=
  ∀ n : ℕ, ∀ (f : Raw G M) (g : Raw D M), Regular n f → Cycle n g → d f = res p g →
    ∃ (a : Raw G M) (b : Raw E M),
      Regular (n-1) a ∧ Regular n b ∧ d b = res u g ∧ d a = f - res q b

lemma join_lower (h : Refines p q u) (g : Raw D M) :
    res u (join p g) = join q (res u g) := by
  funext x y; simp [res_apply,join,List.map_map,Function.comp_def,h.agree]
lemma lower_pull (h : Refines p q u) (g : Raw D M) :
    res q (res u g) = res p g := by rw [res_res,show u ∘ q = p from funext h.agree]

lemma Ladder.fill (s : Ladder M 5 p q u) {f : Raw G M} {g : Raw D M} (hf : Pure n f) (hi : Invariant f)
    (hg : Cycle n g) (he : d f = res p g) :
    ∃ X : Mix E G M, Equi q X ∧ X [] = f ∧ T X = join q (res u g) := by
  let L : Mix D G M := aloneLeft f
  have hb : VBound (n+1+1) (join p g - T L) := by
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      have hL : VBound (n+1) L := bound_alone hf
      rw [map_sub,bound_join hg.1 _ _ hk,T_def,map_add,trim_d,trim_sign,trim_v,
        hL _ (by omega),hL _ (by omega),map_zero,map_zero,map_zero,add_zero,sub_zero]
  have hc : T (join p g - T L) = 0 := by
    rw [map_sub,T_join,hg.eq,join_zero,TT,sub_zero]
  obtain ⟨Y,hY,hy,hy'⟩ := climb_all (n+1) s (by omega) hb hc
    ((equi_join hg.2.1 _).sub (equi_alone hi _).tot) (by
      rw [Pi.sub_apply,join_nil,T_nil,show L [] = f from rfl,he,sub_self])

  refine ⟨Y+res u L,hY.add (s.refines.equi (equi_alone hi _)),by
    rw [Pi.add_apply,hy,zero_add]; rfl,?_⟩
  rw [map_add,hy',map_sub,total_res,sub_add_cancel,join_lower s.refines]

lemma Ladder.cone (s : Ladder M 5 p q u) : ConeStep p q u M := by
  intro n f g hf hg he
  obtain ⟨X,hX,hx,hx'⟩ := s.fill hf.1 hf.2.1 hg he
  let b := post (ev []) X
  have hc : d b = res u g := by unfold b; rw [← post_empty,hx',join_empty]
  have hi := hX.right s.refines.onto
  have hr : Regular n (crop n b) := ⟨pure_crop _ _,hi.crop _,by
    simp [crop,b,post_app,hx,show ev [] f = 0 from hf.2.2]⟩
  have hd : d (crop n b) = res u g := by rw [crop_d,hc,crop_self (hg.1.res _)]
  cases n with
  | zero =>
    exact ⟨0,_,Regular.zero,hr,hd,by rw [hr.vanish,hf.vanish,map_zero,map_zero,sub_zero]⟩
  | succ n =>
    have e := total_last (hX.sub (equi_join hi _))
      (by rw [map_sub,hx',T_join,hc,sub_self])
      (by intro x; exact (congrFun (congrArg (fun v => b - v) (join_empty q b)) x).trans (congrFun (sub_self b) x)) n
    rw [Pi.sub_apply,hx,join_nil] at e
    obtain ⟨a,ha,ha',ha0,ea⟩ := e
    refine ⟨a,_,⟨ha,ha',ha0⟩,hr,hd,?_⟩
    rw [show d a = _ from ea]
    change cut (n+1) _ = _
    rw [map_sub,cut_apply _ f,crop_self hf.1]
    funext l; simp [res_apply,cut_apply,crop,b]

end ProfiniteFibres.Ordinary
