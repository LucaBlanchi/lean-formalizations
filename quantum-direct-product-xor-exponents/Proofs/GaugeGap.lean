module

public import Proofs.Gauge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The leading gap is the signed adversary slack. Completing its square
removes the whole quadratic term without any spectral gap assumption. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Bend
open Finset Layers
open scoped Classical
variable {X A : Type} [Fintype X] {enc : X → Cube A} {F : Vec X} {D : ℝ}

def rate (C s : ℝ) := 1+2*s+2*s^2+C*s^3

namespace Witness
variable (W : Witness enc F D) (i : A) (a C s : ℝ)

def cin (u : Vec X) :=
  W.tail a s u 0 + 2*(W.second u+s*W.tail a s u 0) +
  2*(W.first u + s*(W.second u+s*W.tail a s u 0)) +
  C*norm2 (W.gauge a s u)

theorem input_expansion (u : Vec X) :
    rate C s * norm2 (W.gauge a s u) = norm2 u + s*(2*norm2 u + W.first u +
      s*(2*norm2 u + 2*W.first u + W.second u + s*W.cin a C s u)) := by
  have he := W.expand a s u 0
  rw [smul_zero,add_zero,zero_dot] at he
  rw [cin,rate,he];ring

def tilt (u : Vec X) := u - (1/2:ℝ) • (W.H u + query enc i (W.H (query enc i u)))

theorem second_gap (u : Vec X) :
    2*norm2 u + 2*W.first u + W.second u - W.second (query enc i u) =
    dot (W.R i u) (W.tilt i u) := by
  let v := query enc i u
  let z := W.H v
  have h₁ : dot (query enc i z) u = dot z v := query_self _ _ _ _
  have h₂ : dot (query enc i z) (query enc i z) = dot z z := query_dot _ _ _ _
  have h₃ : dot v v = dot u u := query_dot _ _ _ _
  rw [first,second,second,tilt,slack_eq]
  change 2*norm2 u + 2*(-dot (W.H u) u) + _ - (norm2 z/2-D^2*norm2 v/4) =
    dot ((2:ℝ) • u-W.H u+query enc i z) (u-(1/2:ℝ) • (W.H u+query enc i z))
  simp only [norm2,addition,dot_sub,sub_right,scale_right,dot_scale,add_right,h₁,h₂,h₃,
    dot_comm u (W.H u),dot_comm u (query enc i z),dot_comm (query enc i z) (W.H u)]
  ring

def step (s : ℝ) (u v : Vec X) := query enc i (u+s^2 • W.M i v)

def gap (u v : Vec X) :=
  rate C s * norm2 (W.gauge a s u) - norm2 (W.gauge a s (W.step i s u v))

def residual (u v : Vec X) :=
  W.cin a C s u - W.tail a s (query enc i u) (query enc i (W.M i v))

theorem gap_expansion (u v : Vec X) :
    W.gap i a C s u v = s*(dot (W.R i u) u +
      s*(dot (W.R i u) (W.tilt i u) - 2*dot (W.M i v) u + s*W.residual i a C s u v)) := by
  rw [gap,input_expansion,step,map_add,map_smul,W.expand,←second_gap,residual]
  have h : norm2 (query enc i u) = norm2 u := query_dot _ _ _ _
  rw [h,query_dot,slack_eq,addition,dot_sub,dot_scale,query_self]
  unfold first norm2
  ring

def rest (u v z : Vec X) := W.residual i a C s u v - dot (W.R i z) z

theorem complete (u v z : Vec X) :
    W.gap i a C s u v =
      s*dot (W.R i (u+s • z)) (u+s • z) +
      s^2*(dot (W.R i u) (W.tilt i u) - 2*dot (W.M i v) u - 2*dot (W.R i u) z) +
      s^3*W.rest i a C s u v z := by
  rw [gap_expansion,rest,map_add,map_smul,addition,add_right,add_right,dot_scale,scale_right,scale_right,
    dot_scale,W.symmetric i z u,dot_comm z (W.R i u)]
  ring

theorem rest_zero (u v z : Vec X) :
    W.rest i a C 0 u v z = W.rest i 0 0 0 u 0 z + C*norm2 u +
      2*dot (W.H (query enc i u)) (query enc i (W.M i v)) +
      a * (dot (W.B (query enc i u)) (query enc i u) - dot (W.B u) u) := by
  simp only [rest,residual,cin,tail_zero,map_zero,zero_mul,zero_smul,gauge_eq,add_zero,dot_zero]
  ring

theorem rest_gain (ha : 0 ≤ a) {u : Vec X} (hu : dot (W.R i u) u = 0) (z : Vec X) :
    W.rest i 0 0 0 u 0 z + C*norm2 u ≤ W.rest i a C 0 u (a • u) z := by
  rw [W.rest_zero i a C,map_smul,map_smul,scale_right,W.gain i (W.kernel i hu),W.B_eval,W.B_eval]
  nlinarith only [mul_nonneg ha (mul_nonneg W.pos.le (sq_nonneg (dot 1 u))),
    mul_nonneg ha (mul_nonneg W.pos.le (sq_nonneg (dot 1 (query enc i u))))]

end Witness
end DirectProduct.Bend
