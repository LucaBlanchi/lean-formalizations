module

public import Proofs.LayerTangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A second-order perturbation of a signed adversary. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Layers
open Finset
open scoped Classical

variable {X A : Type} [Fintype X] {H : End X} {F x y v : Vec X} {enc : X → Cube A} {c s z a r : ℝ}


def bounded (H : End X) (c : ℝ) :=
  1 ≤ c ∧ ∀ x,dot (H x) (H x) ≤ c * dot x x ∧ dot (H x) x ≤ c * dot x x

theorem finite_bound (H : End X) (hs : self H) : ∃ c, bounded H c := by
  let e (i : X) : Vec X := fun j => if j=i then 1 else 0
  let c := ∑ i,dot (H (e i)) (H (e i))
  have hc : 0 ≤ c := sum_nonneg fun _ _ => dot_nonneg _
  refine ⟨1+c,by linarith,fun x => ?_⟩
  have he (i : X) : H x i = dot (H (e i)) x := by rw [hs];simp [dot,e]
  have h : dot (H x) (H x) ≤ c*dot x x := by
    unfold c;rw [sum_mul]
    apply sum_le_sum;intro i _
    rw [he,←sq]
    exact dot_bound _ _
  have hx := dot_nonneg x
  have hm := dot_nonneg (H x-x)
  rw [dot_sub,sub_right,sub_right,dot_comm x (H x)] at hm
  constructor <;> nlinarith only [hm,h,hx,mul_nonneg hc hx]

def q (H : End X) (c s : ℝ) (x : Vec X) := (1+s^2*c)*dot x x - s*dot (H x) x

theorem q_scale (H : End X) (c s a : ℝ) (x : Vec X) :
    q H c s (a • x) = a^2*q H c s x := by
  rw [q,q,map_smul,dot_scale,dot_scale,scale_right,scale_right];ring

theorem q_pos (hb : bounded H c) (hd : 0 < dot v v) : 0 < q H c s v := by
  have he := dot_nonneg (v-s • H v)
  rw [dot_sub,sub_right,sub_right,dot_scale,dot_scale,scale_right,scale_right,dot_comm v (H v)] at he
  have hc := hb.1
  unfold q
  nlinarith only [he,hd,mul_le_mul_of_nonneg_left (hb.2 v).1 (sq_nonneg s),
    mul_nonneg (sq_nonneg s) (mul_nonneg (show 0 ≤ c by linarith) hd.le)]

theorem q_dual (hs : self H) (hb : bounded H c) (s : ℝ) (x y : Vec X) :
    2*dot x y ≤ q H c s x + q H c (-s) y := by
  have he := dot_nonneg ((x-y) - (s/2) • (H (x+y)))
  rw [dot_sub,sub_right (x-y),sub_right ((s/2) • (H (x+y))),dot_scale,dot_scale,scale_right,scale_right,
    dot_comm (x-y) (H (x+y)),sub_right (H (x+y)),dot_sub x y,sub_right x,sub_right y,dot_comm y x] at he
  have hu : dot (H (x+y)) x - dot (H (x+y)) y = dot (H x) x - dot (H y) y := by
    rw [map_add,addition,addition,hs y x,dot_comm y (H x)];ring
  have ht := (hb.2 (x+y)).1
  have hw := dot_nonneg (x-y)
  rw [dot_sub,sub_right,sub_right,dot_comm y x] at hw
  rw [addition,add_right,add_right,dot_comm y x] at ht
  have hi : dot (H (x+y)) (H (x+y)) ≤ 4*c*(dot x x+dot y y) := by
    have hc : 0 ≤ c := by linarith [hb.1]
    nlinarith only [ht,mul_nonneg hc (dot_nonneg x),mul_nonneg hc (dot_nonneg y),
      mul_nonneg hc hw]
  unfold q
  nlinarith only [he,congrArg (fun t => s*t) hu,mul_le_mul_of_nonneg_left hi (sq_nonneg s)]

theorem q_flip (ha : admissible enc F H) (hf : ∀ i,F i*F i=1) (s : ℝ) (v : Vec X) :
    q H c (-s) (diag F v) = q H c s v := by
  have he (x : Vec X) : dot (diag F x) (diag F v) = dot x v := by
    unfold dot;apply sum_congr rfl;intro i _
    simp only [diag_apply,mul_mul_mul_comm (F i) (x i) _ _,hf,one_mul]
  have hn (x y : Vec X) : dot (-x) y = -dot x y := by simp [dot,sum_neg_distrib]
  rw [q,q,ha.2.1,hn,he,he];ring

theorem q_test (ha : admissible enc F H) (hf : ∀ i,F i*F i=1) (hb : bounded H c)
    (hd : 0 < dot v v) (x : Vec X) : (dot x (diag F v))^2 ≤ q H c s v * q H c s x := by
  let y := diag F v
  let t := q H c s v
  have he := q_dual ha.1 hb s (t • x) ((dot x y) • y)
  rw [dot_scale,scale_right,q_scale,q_scale,q_flip ha hf] at he
  apply le_of_mul_le_mul_left _ (q_pos (s:=s) hb hd)
  unfold t y at *
  linarith only [he]

end DirectProduct.Layers
