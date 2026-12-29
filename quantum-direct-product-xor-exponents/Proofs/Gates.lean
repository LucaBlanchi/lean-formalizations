module

public import Proofs.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A simultaneous change of coordinates for families with equal Gram
matrices, obtained by finite induction using reflections. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical

variable {W I X A : Type} [Fintype W] [Fintype I]

theorem dot_comm (u v : Vec W) : dot u v = dot v u := by simp [dot,mul_comm]


theorem dot_ne {u : Vec W} (h : u ≠ 0) : dot u u ≠ 0 := by
  intro he
  apply h
  ext i
  have hh : u i*u i ≤ dot u u :=
    single_le_sum (f:=fun i => u i*u i) (fun _ _ => mul_self_nonneg _) (mem_univ i)
  change u i = 0
  nlinarith

theorem dot_sub (a b c : Vec W) : dot (a-b) c = dot a c - dot b c := by
  simp [dot,sub_mul,sum_sub_distrib]

theorem dot_scale (a b : Vec W) (r : ℝ) : dot (r • a) b = r * dot a b := by
  simp [dot,mul_sum,mul_assoc]

def reflect (d : Vec W) (hd : d ≠ 0) : Gate W where
  act := {
    toFun := fun u => u - (2 * dot u d / dot d d) • d
    map_add' := by
      intro a b
      ext i
      simp only [dot,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib]
      ring
    map_smul' := by
      intro a b
      rw [dot_scale]
      ext i
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
      ring }
  preserve u v := by
    simp only [LinearMap.coe_mk,AddHom.coe_mk]
    rw [dot_sub,dot_scale,dot_comm u,dot_sub,dot_scale,dot_comm d (v-_),dot_sub,dot_scale,
      dot_comm v u,dot_comm d u]
    have hn := dot_ne hd
    field_simp
    ring

theorem reflect_pair (u v : Vec W) (h : dot u u = dot v v) (hd : u-v ≠ 0) :
    (reflect (u-v) hd).act u = v := by
  have eq : 2 * dot u (u-v) = dot (u-v) (u-v) := by
    rw [dot_sub,dot_comm u,dot_sub,dot_comm v (u-v),dot_sub,dot_comm v u,h]
    ring
  change u - (2 * dot u (u-v) / dot (u-v) (u-v)) • (u-v) = _
  rw [eq,div_self (dot_ne hd),one_smul,sub_sub_cancel]

theorem reflect_fix (u v w : Vec W) (h : dot u w = dot v w) (hd : u-v ≠ 0) :
    (reflect (u-v) hd).act w = w := by
  change w - (2 * dot w (u-v) / dot (u-v) (u-v)) • (u-v) = _
  rw [dot_comm w,dot_sub,h]
  simp

def gateId (W : Type) [Fintype W] : Gate W := ⟨LinearMap.id,fun _ _ => rfl⟩

def after (G H : Gate W) : Gate W :=
  ⟨G.act.comp H.act,fun _ _ => by rw [LinearMap.comp_apply,LinearMap.comp_apply,G.preserve,H.preserve]⟩

theorem align [Fintype X] (a b : X → Vec W) (e : gram a = gram b) :
    ∃ G : Gate W,∀ x,G.act (a x) = b x := by
  suffices ∀ s : Finset X, ∃ G : Gate W,∀ x ∈ s,G.act (a x) = b x by
    obtain ⟨G,hG⟩ := this univ
    exact ⟨G,fun x => hG x (mem_univ _)⟩
  have eq (x y : X) : dot (a x) (a y) = dot (b x) (b y) := congrFun (congrFun e x) y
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

def extend (G : Gate W) (I : Type) [Fintype I] : Gate (W ⊕ I) where
  act := {
    toFun := fun a => Sum.elim (G.act (fun i => a (.inl i))) (fun j => a (.inr j))
    map_add' a b := by
      have e : (fun i => (a+b) (Sum.inl i)) =
          (fun i => a (Sum.inl i)) + (fun i => b (Sum.inl i)) := rfl
      rw [e,map_add]
      ext i;cases i <;>rfl
    map_smul' c a := by
      have e : (fun i => (c • a) (Sum.inl i)) = c • (fun i => a (Sum.inl i)) := rfl
      rw [e,map_smul]
      ext i;cases i <;>rfl }
  preserve u v := by
    simp only [LinearMap.coe_mk,AddHom.coe_mk,dot_join,G.preserve]
    simp [dot,Fintype.sum_sum_type]

theorem Pure.expand {t : ℕ} {u : Cube A → Vec W} (h : Pure A W t u)
    (I : Type) [Fintype I] : Pure A (W ⊕ I) t (fun x => Sum.elim (u x) 0) := by
  induction h with
  | start a ha => exact .start _ (by rw [dot_join,ha]; simp [dot])
  | free _ G ih => exact ih.free (extend G I)
  | query _ p ih =>
    convert ih.query (Sum.elim p (fun _ => none)) using 1
    ext x i
    cases i <;>simp [phase]

end DirectProduct
