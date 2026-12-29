module

public import Proofs.LayerUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A feasible supporting form attaining the complementary-layer value. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Layers
open Finset
open scoped Classical

variable {n h j b : ℕ} {z : ℝ} {S T : Finset (Fin n)} {g f : Vec (Label n h)} {B : End (Label n h)} {i : Fin n}


def scoreForm {X : Type} [Fintype X] (B : End X) (m : ℝ) : MetricForm X where
  toFun H := (m / Fintype.card X) * ∑ x, B (H x) x
  map_add' := by intros;simp [Finset.sum_add_distrib,mul_add]
  map_smul' := by intros;simp [←Finset.mul_sum,mul_left_comm]

theorem evaluate {X : Type} [Fintype X] (B : End X) (m : ℝ) (v : Vec X) :
    scoreForm B m (ray v) = (m / Fintype.card X) * dot (B v) v := by
  change _ * ∑ x, B (v x • v) x = _
  simp [dot,mul_comm]

theorem norm_target (n h : ℕ) :
    dot (target : Vec (Label n h)) target = (Fintype.card (Label n h) : ℝ) := by
  simp [dot]

theorem cost_bound [Nonempty (Label n h)] (hs : self B) (hB : Acts b z B)
    (hr : ∀ x,B x ∈ W b z) (hb : 0 < b) (hz : 0 < z) (hz' : z ≤ 1) (v : Vec (Label n h)) :
    (dot (signed (uniformLaw _) target) v)^2 ≤ scoreForm B (responseAt b z h) (ray v) := by
  let N := (Fintype.card (Label n h) : ℝ)
  let m := responseAt b z h
  have hn : 0 < N := by unfold N;positivity
  have hm : 0 < m := (response_bounds hb hz hz').1
  have hh : B target = m⁻¹ • target := by
    have e : flip (1 : Vec (Label n h)) = target := by ext;simp [flip]
    simpa only [e] using Face.start.high hB
  have pos := metric_positive hs hB hr hb hz hz' (v - (dot target v/N) • target)
  rw [map_sub,map_smul,hh,dot_sub,sub_right,sub_right,dot_scale,scale_right,scale_right,
    dot_scale,dot_scale,dot_scale,norm_target,hs v target,hh,scale_right,dot_comm v target] at pos
  rw [evaluate,show signed (uniformLaw _) (target : Vec (Label n h)) = N⁻¹ • target from rfl,
    dot_scale]
  change (N⁻¹ * dot target v)^2 ≤ m/N * dot (B v) v
  change 0 ≤ dot (B v) v - dot target v/N * (m⁻¹ * dot target v) -
    (dot target v/N * (m⁻¹ * dot target v) - dot target v/N * (dot target v/N * (m⁻¹ * N))) at pos
  field_simp at pos ⊢
  linarith

theorem layer_price (hn : b+2*h=n) (hb : 0 < b) (hz : 0 < z) (hz' : z ≤ 1) :
    cohValue code (signed (uniformLaw (Label n h)) target) z = (responseAt b z h)^2 := by
  let _ : Nonempty (Label n h) := layer_nonempty (by omega)
  obtain ⟨B,hs,hr,hB⟩ := spectrum b n h z
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨scoreForm B (responseAt b z h),⟨cost_bound hs hB hr hb hz hz',?_⟩,?_⟩
    · intro i v
      rw [switch,evaluate,evaluate,mul_left_comm]
      have hp := (response_bounds (j:=h) hb hz hz').1
      exact mul_le_mul_of_nonneg_left (contraction hs hB hr hn hb hz hz' i v) (by positivity)
    have ht : ray (1:Vec (Label n h)) = 1 := by ext;simp [ray]
    rw [←ht,evaluate,Face.start.lower hB,dot_scale]
    have hn' : 0 < (Fintype.card (Label n h) : ℝ) := by positivity
    rw [show dot (1:Vec (Label n h)) 1 = (Fintype.card (Label n h) : ℝ) by simp [dot]];field_simp
  rintro a ⟨P,hP,rfl⟩
  exact lower_price hn hb hz hz' hP

end DirectProduct.Layers
