module

public import Proofs.LayerDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Orthogonal projection, and a local test against negative eigenspaces. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Layers
open Finset
open scoped Classical

variable {X : Type} [Fintype X]


abbrev End (X : Type) := Vec X →ₗ[ℝ] Vec X

theorem addition (u v w : Vec X) : dot (u+v) w = dot u w + dot v w := by
  simp [dot,add_mul,sum_add_distrib]

theorem add_right (u v w : Vec X) : dot u (v+w) = dot u v + dot u w := by
  simp [dot,mul_add,sum_add_distrib]

theorem sub_right (u v w : Vec X) : dot u (v-w) = dot u v - dot u w := by
  simp [dot,mul_sub,sum_sub_distrib]

theorem scale_right (u v : Vec X) (r : ℝ) : dot u (r • v) = r * dot u v := by
  rw [dot_comm,dot_scale,dot_comm]

@[simp] theorem dot_zero (x : Vec X) : dot x 0 = 0 := by simp [dot]
@[simp] theorem zero_dot (x : Vec X) : dot 0 x = 0 := by simp [dot]

def pairing (U : Submodule ℝ (Vec X)) : Vec X →ₗ[ℝ] (U →ₗ[ℝ] ℝ) where
  toFun x :=
    { toFun := fun u => dot x u
      map_add' u v := add_right _ _ _
      map_smul' c u := scale_right _ _ _ }
  map_add' x y := by ext u;exact addition _ _ _
  map_smul' c x := by ext u;exact dot_scale _ _ _

theorem project (U : Submodule ℝ (Vec X)) (v : Vec X) :
    ∃ x ∈ U, ∀ y ∈ U, dot x y = dot v y := by
  let f := (pairing U).comp U.subtype
  have he : Function.Injective f := by
    intro x y e
    by_contra hn
    have hu : (x:Vec X)-y ≠ 0 := sub_ne_zero.mpr (fun h => hn (Subtype.ext h))
    apply dot_ne hu
    rw [dot_sub]
    exact sub_eq_zero.mpr (DFunLike.congr_fun e (x-y))
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K:=ℝ) (V:=U)).symm).mp he (pairing U v)
  exact ⟨x.val,x.property,fun y hy => DFunLike.congr_fun hx ⟨y,hy⟩⟩

def self (A : End X) := ∀ u v, dot (A u) v = dot u (A v)
def good (A : End X) : Submodule ℝ (Vec X) where
  carrier := {u | ∀ w : Vec X, ∀ l : ℝ, l < 0 → A w = l • w → dot w u = 0}
  add_mem' := fun {a b} ha hb w l hl hw => by rw [add_right,ha w l hl hw,hb w l hl hw,zero_add]
  smul_mem' := fun c a ha w l hl hw => by rw [scale_right,ha w l hl hw,mul_zero]
  zero_mem' := fun _ _ _ _ => dot_zero _

theorem local_good {A : End X} (ha : self A) (U : Submodule ℝ (Vec X))
    (hU : ∀ u ∈ U, A u ∈ U) (hp : ∀ u ∈ U, 0 ≤ dot (A u) u) : U ≤ good A := by
  intro u hu w l hl hw
  obtain ⟨x,hx,e⟩ := project U w
  rw [←e u hu]
  suffices x=0 by simp [this]
  by_contra hn
  have hh : dot (A x) x = l*dot x x := by
    rw [ha,e _ (hU x hx),←ha,hw,dot_scale,e x hx]
  have h := hp x hx
  rw [hh] at h
  exact not_lt_of_ge h (mul_neg_of_neg_of_pos hl (lt_of_le_of_ne (dot_nonneg x) (Ne.symm (dot_ne hn))))

end DirectProduct.Layers
