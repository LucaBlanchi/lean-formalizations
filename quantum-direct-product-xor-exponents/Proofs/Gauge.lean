module

public import Proofs.Bend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A polynomial gauge whose endpoint eigenvalues are linear except for
a deliberate cubic correction at the initial label. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Bend
open Finset Layers
open scoped Classical
variable {X A : Type} [Fintype X] {enc : X → Cube A} {F : Vec X} {D : ℝ}

@[fun_prop] theorem continuous_dot {I : Type} [TopologicalSpace I] {u v : I → Vec X}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun t => dot (u t) (v t)) := by
  unfold dot
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp hu).mul ((continuous_apply i).comp hv)

def norm2 (u : Vec X) := dot u u

@[fun_prop] theorem continuous_norm2 {I : Type} [TopologicalSpace I] {u : I → Vec X}
    (hu : Continuous u) : Continuous (fun t => norm2 (u t)) := continuous_dot hu hu

theorem norm2_scale (c : ℝ) (u : Vec X) : norm2 (c • u) = c^2*norm2 u := by
  rw [norm2,norm2,dot_scale,scale_right];ring

theorem norm2_expansion (u v : Vec X) (s : ℝ) :
    norm2 (u+s • v) = norm2 u + s*(2*dot u v+s*norm2 v) := by
  unfold norm2
  rw [addition,add_right,add_right,dot_scale,scale_right,scale_right,dot_scale,dot_comm v u]
  ring

def cubic (s : ℝ) (u v w z : Vec X) :=
  2*dot u z+2*dot v (w+s • z)+s*norm2 (w+s • z)

theorem norm2_cubic (u v w z : Vec X) (s : ℝ) :
    norm2 (u+s • (v+s • (w+s • z))) = norm2 u + s*(2*dot u v +
      s*(2*dot u w + norm2 v + s*cubic s u v w z)) := by
  rw [norm2_expansion,norm2_expansion]
  simp only [add_right,scale_right,cubic]
  ring

namespace Witness
variable (W : Witness enc F D) (a s : ℝ)

def lin : End X := (-1/2:ℝ) • W.H
def quad : End X := (1/8:ℝ) • (W.H.comp W.H - D^2 • LinearMap.id)
def corr : End X := (-a/2) • W.B

def gauge : End X :=
  LinearMap.id + s • (W.lin + s • (W.quad + s • W.corr a))

theorem gauge_eq (u : Vec X) : W.gauge a s u =
    u+s • (W.lin u+s • (W.quad u+s • W.corr a u)) := rfl

theorem lin_eq (u : Vec X) : W.lin u = (-1/2:ℝ) • W.H u := rfl
theorem quad_eq (u : Vec X) : W.quad u = (1/8:ℝ) • (W.H (W.H u)-D^2 • u) := rfl
theorem corr_eq (u : Vec X) : W.corr a u = (-a/2) • W.B u := rfl

theorem gauge_self : self (W.gauge a s) := by
  intro u v
  simp only [gauge_eq,lin_eq,quad_eq,corr_eq,addition,add_right,dot_scale,scale_right,dot_sub,sub_right]
  rw [W.ok.1 u v,W.ok.1 (W.H u) v,W.ok.1 u (W.H v),W.B_self]

def gainFactor := W.κ * Fintype.card X / 2

theorem gainFactor_pos [Nonempty X] : 0 < W.gainFactor := by
  have := W.pos
  unfold gainFactor;positivity

theorem initial : W.gauge a s 1 = (1-D*s/2-a*W.gainFactor*s^3) • (1:Vec X) := by
  rw [gauge_eq,lin_eq,quad_eq,corr_eq,W.top,map_smul,W.top,W.B_eq]
  rw [show dot (1:Vec X) 1 = Fintype.card X by simp [dot]]
  ext x;simp [gainFactor];ring

theorem final : W.gauge a s F = (1+D*s/2) • F := by
  rw [gauge_eq,lin_eq,quad_eq,corr_eq,W.bottom,map_smul,W.bottom,W.B_eq,W.orthogonal]
  ext x;simp;ring

def first (u : Vec X) := -dot (W.H u) u
def second (u : Vec X) := norm2 (W.H u)/2-D^2*norm2 u/4

def tail (v w : Vec X) :=
  cubic s v (W.lin v) (W.quad v + w)
    (W.corr a v + W.lin w + s • (W.quad w + s • W.corr a w))

theorem expand (v w : Vec X) : norm2 (W.gauge a s (v + s^2 • w)) =
    norm2 v + s*(W.first v+s*(W.second v+2*dot w v+s*W.tail a s v w)) := by
  have e : W.gauge a s (v + s^2 • w) = v+s • (W.lin v+s • ((W.quad v + w)+s •
      (W.corr a v + W.lin w + s • (W.quad w + s • W.corr a w)))) := by
    rw [map_add,map_smul,gauge_eq,gauge_eq]
    ext;simp;ring
  rw [e,norm2_cubic,tail,first,second,add_right,dot_comm v w]
  have h₁ : 2*dot v (W.lin v) = -dot (W.H v) v := by rw [lin_eq,scale_right,dot_comm];ring
  have h₂ : 2*dot v (W.quad v) + norm2 (W.lin v) = norm2 (W.H v)/2-D^2*norm2 v/4 := by
    rw [lin_eq,norm2_scale,quad_eq,scale_right,sub_right,scale_right,← W.ok.1]
    unfold norm2;ring
  rw [h₁];linarith only [congrArg (fun t => s^2*t) h₂]

theorem tail_zero (v w : Vec X) :
    W.tail a 0 v w = -a * dot (W.B v) v - 2*dot (W.H v) w - dot (W.H v) (W.quad v) := by
  simp only [tail,cubic,zero_smul,add_zero,zero_mul,lin_eq,corr_eq,dot_scale,
    scale_right,add_right,dot_comm v (W.B v),dot_comm v (W.H w),W.ok.1 w v]
  rw [dot_comm w (W.H v)]
  ring

end Witness
end DirectProduct.Bend
