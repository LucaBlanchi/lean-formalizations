module

public import Proofs.MomentGram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A simultaneous change of coordinates for families with equal Gram
matrices, obtained by finite induction using reflections. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Moment
open Finset
open scoped Classical

variable {W I X A : Type} [Fintype W] [Fintype I]

theorem ne_inner {u : Vec W} (h : u ≠ 0) : inner u u ≠ 0 := fun e => h (definite e)

def reflect (d : Vec W) (hd : d ≠ 0) : Gate W where
  act := {
    toFun := fun u => u - (2 * inner u d / inner d d) • d
    map_add' := by
      intro a b
      ext i
      simp only [inner,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib]
      ring
    map_smul' := by
      intro a b
      rw [scale_left]
      ext i
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
      ring }
  preserve u v := by
    simp only [LinearMap.coe_mk,AddHom.coe_mk]
    rw [sub_left,scale_left,symm u,sub_left,scale_left,symm d (v-_),sub_left,scale_left,
      symm v u,symm d u]
    have hn := ne_inner hd
    field_simp
    ring

theorem reflect_pair (u v : Vec W) (h : inner u u = inner v v) (hd : u-v ≠ 0) :
    (reflect (u-v) hd).act u = v := by
  have eq : 2 * inner u (u-v) = inner (u-v) (u-v) := by
    rw [sub_left,symm u,sub_left,symm v (u-v),sub_left,symm v u,h]
    ring
  change u - (2 * inner u (u-v) / inner (u-v) (u-v)) • (u-v) = _
  rw [eq,div_self (ne_inner hd),one_smul,sub_sub_cancel]

theorem reflect_fix (u v w : Vec W) (h : inner u w = inner v w) (hd : u-v ≠ 0) :
    (reflect (u-v) hd).act w = w := by
  change w - (2 * inner w (u-v) / inner (u-v) (u-v)) • (u-v) = _
  rw [symm w,sub_left,h]
  simp

def gateId (W : Type) [Fintype W] : Gate W := ⟨LinearMap.id,fun _ _ => rfl⟩

def after (G H : Gate W) : Gate W :=
  ⟨G.act.comp H.act,fun _ _ => by rw [LinearMap.comp_apply,LinearMap.comp_apply,G.preserve,H.preserve]⟩

theorem align [Fintype X] (a b : X → Vec W) (e : gram a = gram b) :
    ∃ G : Gate W,∀ x,G.act (a x) = b x := by
  suffices ∀ s : Finset X, ∃ G : Gate W,∀ x ∈ s,G.act (a x) = b x by
    obtain ⟨G,hG⟩ := this univ
    exact ⟨G,fun x => hG x (mem_univ _)⟩
  have eq (x y : X) : inner (a x) (a y) = inner (b x) (b y) := congrFun (congrFun e x) y
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨gateId W,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨H,hH⟩ := ih
    by_cases h : H.act (a x) = b x
    · refine ⟨H,fun y hy => ?_⟩
      rcases mem_insert.mp hy with rfl|hy
      · exact h
      · exact hH y hy
    let G := reflect (H.act (a x)-b x) (sub_ne_zero.mpr h)
    refine ⟨after G H,fun y hy => ?_⟩
    rcases mem_insert.mp hy with rfl|hy
    · refine reflect_pair _ _ ?_ (sub_ne_zero.mpr h);rw [H.preserve,eq]
    refine Eq.trans (reflect_fix _ _ _ ?_ (sub_ne_zero.mpr h)) (hH y hy)
    rw [H.preserve,eq,hH y hy]

end ParityComposition.Moment
