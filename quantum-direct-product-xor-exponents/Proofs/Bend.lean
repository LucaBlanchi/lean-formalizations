module

public import Proofs.Saturation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A rank-two deformation supported at the initial label vector.
The signed adversary slack vanishes on the critical directions, and its
product with the signed adversary has a strictly positive curvature there. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Bend
open Finset Layers
open scoped Classical
variable {X A : Type} [Fintype X] {enc : X → Cube A} {F : Vec X} {D : ℝ}

def query (enc : X → Cube A) (i : A) : End X :=
  Layers.diag (fun x => phase (enc x) (some i))

theorem query_self (enc : X → Cube A) (i : A) : self (query enc i) := by
  intro u v
  exact sum_congr rfl fun x _ => by simp [query,Layers.diag,mul_left_comm,mul_assoc]

omit [Fintype X] in
theorem query_twice (enc : X → Cube A) (i : A) (u : Vec X) :
    query enc i (query enc i u) = u := by ext x;simp [query,Layers.diag,← mul_assoc,phase_sq]

theorem query_dot (enc : X → Cube A) (i : A) (u v : Vec X) :
    dot (query enc i u) (query enc i v) = dot u v := by
  rw [query_self,query_twice]

def slack (H : End X) (enc : X → Cube A) (i : A) : End X :=
  (2:ℝ) • LinearMap.id - H + (query enc i).comp (H.comp (query enc i))

omit [Fintype X] in
theorem slack_eq (H : End X) (enc : X → Cube A) (i : A) (v : Vec X) :
    slack H enc i v = (2:ℝ) • v - H v + query enc i (H (query enc i v)) := rfl

structure Witness (enc : X → Cube A) (F : Vec X) (D : ℝ) where
  H : End X
  κ : ℝ
  r : ℝ
  pos : 0 < κ
  dp : 0 < D
  hf : ∀ x,F x*F x=1
  ok : admissible enc F H
  top : H 1 = D • (1:Vec X)
  curve : ∀ i,H (slack H enc i 1) = κ • (1:Vec X) - r • slack H enc i 1

namespace Witness
variable (W : Witness enc F D) (i : A)
abbrev R := slack W.H enc i

theorem bottom : W.H F = (-D) • F := by
  have he := W.ok.2.1 1
  rw [W.top,map_smul,show Layers.diag F 1 = F by ext;simp [Layers.diag]] at he
  rw [neg_smul,he]

include W in
theorem orthogonal : dot (1:Vec X) F = 0 := by
  have h := W.ok.1 1 F
  rw [W.top,W.bottom,dot_scale,scale_right] at h
  exact (mul_eq_zero.mp (show D*dot (1:Vec X) F = 0 by linarith)).resolve_left W.dp.ne'

theorem symmetric : self (W.R i) := by
  intro v u
  rw [slack_eq,slack_eq,addition,add_right,dot_sub,sub_right,dot_scale,scale_right,W.ok.1,
    query_self,W.ok.1,query_self]

theorem nonneg (u : Vec X) : 0 ≤ dot (W.R i u) u := by
  rw [slack_eq,addition,dot_sub,dot_scale,query_self]
  have h : dot (W.H u) u - dot (W.H (query enc i u)) (query enc i u) ≤ 2*dot u u :=
    W.ok.2.2 i u
  linarith

theorem kernel {u : Vec X} (hu : dot (W.R i u) u = 0) : W.R i u = 0 := by
  let v := W.R i u
  let a := dot v v
  let b := dot (W.R i v) v
  have h := W.nonneg i ((-(b+1)) • u + a • v)
  simp only [map_add,map_smul,addition,add_right,dot_scale,scale_right,hu] at h
  rw [W.symmetric i v u] at h
  change 0 ≤ -(b+1)*(-(b+1)*0+a*a) + a*(-(b+1)*a+a*b) at h
  by_contra hn
  have ha : 0 < a := dot_pos _ hn
  have hb : 0 ≤ b := W.nonneg i v
  nlinarith only [h,mul_nonneg hb (sq_nonneg a),sq_pos_of_pos ha]

def outer (v u : Vec X) : End X where
  toFun x := dot u x • v
  map_add' x y := by rw [add_right,add_smul]
  map_smul' c x := by rw [scale_right,mul_smul];rfl

def M : End X := outer (W.R i 1) 1 - outer 1 (W.R i 1)
def B : End X := W.κ • outer 1 1

theorem M_eq (u : Vec X) :
    W.M i u = dot 1 u • W.R i 1 - dot (W.R i 1) u • (1:Vec X) := rfl

theorem B_eq (u : Vec X) : W.B u = W.κ • (dot 1 u • (1:Vec X)) := rfl

theorem B_self : self W.B := by
  intro u v
  rw [W.B_eq,W.B_eq,dot_scale,dot_scale,scale_right,scale_right,dot_comm u];ring

theorem B_eval (u : Vec X) : dot (W.B u) u = W.κ * (dot 1 u)^2 := by
  rw [W.B_eq,dot_scale,dot_scale];ring

theorem cross (u v : Vec X) :
    dot (W.M i v) u = dot 1 v * dot (W.R i u) 1 - dot (W.R i v) 1 * dot 1 u := by
  rw [W.M_eq,dot_sub,dot_scale,dot_scale,W.symmetric i u 1,dot_comm u,W.symmetric i v 1,dot_comm v]

theorem skew (u : Vec X) : dot (W.M i u) u = 0 := by rw [W.cross];ring

theorem gain {u : Vec X} (hu : W.R i u = 0) :
    dot (W.H (query enc i u)) (query enc i (W.M i u)) = W.κ * (dot 1 u)^2 := by
  have hz : dot (W.R i 1) u = 0 := by rw [W.symmetric i,hu,dot_zero]
  have he : query enc i (W.H (query enc i u)) = W.H u - (2:ℝ) • u := by
    rw [slack_eq] at hu
    exact (eq_neg_of_add_eq_zero_right hu).trans (neg_sub _ _)
  rw [← query_self,he,dot_sub,dot_scale,dot_comm u,W.skew,W.M_eq,hz,zero_smul,sub_zero,
    scale_right,W.ok.1,W.curve,sub_right,scale_right,scale_right,dot_comm u,
    dot_comm u (W.R i 1),hz]
  ring

end Witness
end DirectProduct.Bend
