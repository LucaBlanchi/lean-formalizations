module

public import Proofs.Concat
public import Proofs.VerticalDescent

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
def OrdinaryComparison {G D : Type} [Group G] [Group D] (p : G →* D)
    (M : Type) [AddCommGroup M] :=
  ∀ n : ℕ, (∀ f : Raw G M, Cycle n f →
    ∃ b : Raw D M, Cycle n b ∧ Exact n (f - pre p b)) ∧
  (∀ g : Raw D M, Cycle n g → Exact n (pre p g) → Exact n g)
variable {G D M : Type} [Group G] [Group D] [AddCommGroup M]
  {p : G →* D} {F H : Mix D G M} {n : ℕ}

lemma crop_self {X : Type} {f : Raw X M} (h : Pure n f) : crop n f = f := by
  apply (pure_crop _ _).eq h
  intro l hl; simp [crop,hl]
lemma Invariant.crop {f : Raw G M} (h : Invariant f) (n : ℕ) :
    Invariant (Ordinary.crop n f) := by
  intro a; funext l
  simp only [pre,Ordinary.crop,List.length_map,show f (l.map (a * ·)) = _ from congrFun (h a) l]
omit [Group G] [Group D] in
lemma post_empty (F : Mix D G M) : post (ev []) (T F) = d (post (ev []) F) := by
  rw [← post_d]; funext x; exact T_nil' _ _

variable (s : Scaler p M)
include s
lemma Scaler.fill {f : Raw G M} {g : Raw D M} (hf : Pure n f) (hi : Invariant f)
    (hg : Cycle n g) (he : d f = res p g) :
    ∃ X : Mix D G M, Equi p X ∧ X [] = f ∧ T X = join p g := by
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
  obtain ⟨Y,hY,hy,hy'⟩ := total_first s _ hb hc
    ((equi_join hg.2.1 _).sub (equi_alone hi _).tot) (by
      rw [Pi.sub_apply,join_nil,T_nil,show L [] = f from rfl,he,sub_self])
  exact ⟨Y+L,hY.add (equi_alone hi _),by rw [Pi.add_apply,hy,zero_add]; rfl,
    by rw [map_add,hy',sub_add_cancel]⟩

theorem Scaler.iso : OrdinaryComparison p M := by
  intro n
  constructor
  · intro f hf
    obtain ⟨X,hX,hx,hx'⟩ := s.fill hf.1 hf.2.1
      (show Cycle (n+1) (0:Raw D M) from ⟨Pure.zero,fun _ => rfl,dx_zero⟩)
      (by rw [hf.eq,map_zero])
    rw [join_zero] at hx'
    let b := post (ev []) X
    have hc : d b = 0 := by unfold b; rw [← post_empty,hx',map_zero]
    have hi := hX.right s.onto
    refine ⟨crop (n+1) b,⟨pure_crop _ _,hi.crop _,show d _ = _ by
      rw [crop_d,hc]; funext l; simp [crop]⟩,?_⟩
    have he := total_last (hX.sub (equi_join hi _))
      (by rw [map_sub,hx',T_join,hc,join_zero,sub_zero])
      (by intro x; exact (congrFun (congrArg (fun u => b - u) (join_empty p b)) x).trans (congrFun (sub_self b) x)) n
    rw [Pi.sub_apply,hx,join_nil] at he
    convert he using 1
    change f - res p (cut (n+1) b) = cut (n+1) _
    rw [map_sub,cut_apply _ f,crop_self hf.1]
    funext l; simp [res_apply,cut_apply,crop,b]
  intro g hg he
  obtain ⟨f,hf,hi,hz,he⟩ := he
  obtain ⟨X,hX,hx,hx'⟩ := s.fill hf hi hg he
  refine ⟨crop n (post (ev []) X),pure_crop _ _,(hX.right s.onto).crop _,?_,?_⟩
  · simp [crop,post_app,hx,show ev [] f = 0 from hz]
  change d _ = _
  rw [crop_d,← post_empty,hx',join_empty,crop_self hg.1]

end ProfiniteFibres.Ordinary
