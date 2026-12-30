module

public import Proofs.ClockReach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Expansion of a lossless clock through third order, with trapped modes removed. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Clock
open Finset Layers
open scoped Classical
variable {X A W : Type} [Fintype W] {enc : X → Cube A} {F : Vec X} {d : ℝ}

structure Stage (W : Type) [Fintype W] where
  act : (ℝ × Vec W) →ₗ[ℝ] (ℝ × Vec W)
  preserve : ∀ a b u v, (act (a,u)).1*(act (b,v)).1 + dot (act (a,u)).2 (act (b,v)).2 =
    a*b + dot u v

def atGate (j : W → Option A) (G : Gate (Unit ⊕ W)) (x : Cube A) : Stage W where
  act :=
    { toFun := fun p => separatePort (G.act (joinPort p.1 (phaseMem j x p.2)))
      map_add' := by
        intro a b
        have h : joinPort (a+b).1 (phaseMem j x (a+b).2) =
            joinPort a.1 (phaseMem j x a.2) + joinPort b.1 (phaseMem j x b.2) := by
          ext i;cases i <;>simp [joinPort,phaseMem,mul_add]
        rw [h,map_add]
        rfl
      map_smul' := by
        intro c a
        have h : joinPort (c • a).1 (phaseMem j x (c • a).2) =
            c • joinPort a.1 (phaseMem j x a.2) := by
          ext i;cases i <;>simp [joinPort,phaseMem,mul_left_comm]
        rw [h,map_smul]
        rfl }
  preserve a b u v := by
    change (separatePort (G.act _)).1*(separatePort (G.act _)).1 +
      dot (separatePort (G.act _)).2 (separatePort (G.act _)).2 = _
    rw [← join_dot,port_round,port_round,G.preserve,join_dot,phaseMem_dot]

namespace Stage
variable (S : Stage W)

def delta : End W where
  toFun := fun v => (S.act (0,v)).2 - v
  map_add' a b := by rw [show (0,a+b) = ((0:ℝ),a) + (0,b) by simp,map_add];simp;abel
  map_smul' c a := by rw [show (0,c • a) = c • ((0:ℝ),a) by simp,map_smul];simp [smul_sub]

def mobile (v : Vec W) := ∀ w,S.delta w = 0 → dot v w = 0

theorem trapped {w : Vec W} (hw : S.delta w = 0) : S.act (0,w) = (0,w) := by
  have he : (S.act (0,w)).2 = w := sub_eq_zero.mp hw
  have h := S.preserve 0 0 w w
  rw [he] at h
  exact Prod.ext (by dsimp only; nlinarith) he

theorem mobile_delta (v : Vec W) : S.mobile (S.delta v) := by
  intro w hw
  have h := S.preserve 0 0 v w
  rw [S.trapped hw] at h
  change dot ((S.act (0,v)).2 - v) w = 0
  rw [dot_sub]
  simpa using sub_eq_zero.mpr (show dot (S.act (0,v)).2 w = dot v w by simpa using h)

theorem mobile_of_orthogonal {v : Vec W} (h : ∀ w,dot v (S.delta w) = 0) :
    S.delta v = 0 := by
  have he := h v
  change dot v ((S.act (0,v)).2 - v) = 0 at he
  rw [sub_right] at he
  have ht := S.preserve 0 0 v v
  by_contra hn
  have hp := dot_pos _ hn
  change 0 < dot ((S.act (0,v)).2-v) ((S.act (0,v)).2-v) at hp
  rw [dot_sub,sub_right,sub_right,dot_comm v (S.act (0,v)).2] at hp
  rw [dot_comm v (S.act (0,v)).2] at he
  nlinarith

theorem preimage {v : Vec W} (hv : S.mobile v) :
    ∃ r,S.mobile r ∧ S.delta r = v := by
  obtain ⟨x,⟨w,hw⟩,hx⟩ := project (LinearMap.range S.delta) v
  have ht : S.delta (v-x) = 0 := by
    apply S.mobile_of_orthogonal
    intro z
    rw [dot_sub,hx _ ⟨z,rfl⟩,sub_self]
  have e : v = x := by
    by_contra hn
    have hh := dot_ne (sub_ne_zero.mpr hn)
    apply hh
    rw [dot_sub,hv _ ht,← hw,S.mobile_delta w _ (by rwa [hw]),sub_self]
  obtain ⟨y,hy,hz⟩ := project (LinearMap.ker S.delta) w
  refine ⟨w-y,?_,?_⟩
  · intro z h
    rw [dot_sub,hz _ h,sub_self]
  rw [map_sub,show S.delta y = 0 from hy,sub_zero,hw,e]

theorem reduce {v : Vec W} {f : ℝ} (h : S.act (1,v) = (f,v)) :
    ∃ u,S.mobile u ∧ S.act (1,u) = (f,u) ∧ dot u u ≤ dot v v := by
  obtain ⟨y,hy,hz⟩ := project (LinearMap.ker S.delta) v
  refine ⟨v-y,?_,?_,?_⟩
  · intro z h
    rw [dot_sub,hz _ h,sub_self]
  · rw [show ((1:ℝ),v-y) = (1,v) - (0,y) by simp,map_sub,h,S.trapped hy]
    simp
  rw [dot_sub,sub_right,sub_right,dot_comm y v,← hz y hy]
  linarith [dot_nonneg y]

end Stage

structure Jet (S : Stage W) (f d : ℝ) where
  v : Vec W
  r : Vec W
  w : Vec W
  l : Vec W
  e : ℝ
  base : S.act (1,v) = (f,v)
  first : S.act (0,r) = (-f*d,v+r)
  second : S.act (0,w) = (f*d^2/2,(1/2:ℝ) • v+r+w)
  third : S.act (0,l) = (e,(1/6:ℝ) • v+(1/2:ℝ) • r+w+l)

theorem Stage.jets (S : Stage W) {v : Vec W} {f : ℝ}
    (h : S.act (1,v) = (f,v)) (hv : S.mobile v) (hd : dot v v = d) (hf : f*f=1) :
    Nonempty (Jet S f d) := by
  obtain ⟨r,hr,er⟩ := S.preimage hv
  have h₁ : (S.act (0,r)).2 = v+r := sub_eq_iff_eq_add.mp er
  have h₂ : (S.act (0,r)).1 = -f*d := by
    have t := S.preserve 1 0 v r
    rw [h,h₁] at t
    dsimp only at t
    rw [add_right,hd] at t
    linear_combination f*t - (S.act (0,r)).1*hf
  have h₃ : 2*dot v r = -(d+d^2) := by
    have t := S.preserve 0 0 r r
    rw [h₁,h₂,addition,add_right,add_right,dot_comm r v,hd] at t
    linear_combination t - d^2 * hf
  obtain ⟨w,hw,ew⟩ := S.preimage (v:=(1/2:ℝ) • v+r) (by
    intro z hz;rw [addition,dot_scale,hv _ hz,hr _ hz];ring)
  have h₄ : (S.act (0,w)).2 = (1/2:ℝ) • v+r+w := sub_eq_iff_eq_add.mp ew
  have h₅ : (S.act (0,w)).1 = f*d^2/2 := by
    have t := S.preserve 1 0 v w
    rw [h,h₄] at t
    dsimp only at t
    rw [add_right,add_right,scale_right,hd] at t
    linear_combination f*t - (S.act (0,w)).1*hf - f/2*h₃
  obtain ⟨l,_,el⟩ := S.preimage (v:=(1/6:ℝ) • v+(1/2:ℝ) • r+w) (by
    intro z hz;rw [addition,addition,dot_scale,dot_scale,hv _ hz,hr _ hz,hw _ hz];ring)
  exact ⟨⟨v,r,w,l,_,h,Prod.ext h₂ h₁,Prod.ext h₅ h₄,Prod.ext rfl (sub_eq_iff_eq_add.mp el)⟩⟩

end DirectProduct.Clock
