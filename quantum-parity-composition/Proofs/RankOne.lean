module

public import Proofs.Resolvent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Rank-one resolvent update with explicit trace increment. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Barrier
open Finset
open scoped Classical
variable {W : Type} [Fintype W] {B G : Op W}

def beam (u : Vec W) : Op W := (dot W u).smulRight u

theorem beam_apply (u v : Vec W) : beam u v = inner u v • u := rfl
theorem beam_adj (u v w : Vec W) : inner (beam u v) w = inner v (beam u w) := by
  simp only [beam_apply,scale_left,scale_right,symm v u,mul_comm]

theorem beam_trace (u : Vec W) : tr (beam u) = inner u u := by
  simp only [tr,beam_apply,basis_right];rfl

theorem Inverse.remove (h : Inverse B G) {u : Vec W} (hu : inner (G u) u < 1) :
    ∃ H,Inverse (B-beam u) H ∧ tr H = tr G + inner (G u) (G u) / (1-inner (G u) u) := by
  let c := 1-inner (G u) u
  have hc : 0 < c := sub_pos.mpr hu
  let H := G + c⁻¹ • beam (G u)
  refine ⟨H,⟨fun v w => ?_,fun v hv => ?_,fun v => ?_⟩,?_⟩
  · rw [LinearMap.sub_apply,LinearMap.sub_apply,sub_left,sub_right,h.adj,beam_adj]
  · rw [LinearMap.sub_apply,sub_left,beam_apply,scale_left]
    by_cases hz : inner u v = 0
    · simpa [hz] using h.pos _ hv
    have hh := h.compare u ((inner u v)⁻¹ • v)
    rw [map_smul,scale_left,scale_right,scale_right] at hh
    field_simp at hh
    rw [div_le_iff₀ (sq_pos_of_ne_zero hz)] at hh
    nlinarith [mul_pos (sub_pos.mpr hu) (sq_pos_of_ne_zero hz)]
  · have eq : H v = G v + (inner (G u) v/c) • G u := by
      simp only [H,LinearMap.add_apply,LinearMap.smul_apply,beam_apply,smul_smul,
        div_eq_inv_mul]
    rw [eq,LinearMap.sub_apply,beam_apply,map_add,map_smul,h.right,h.right,
      add_right,scale_right,←h.symmetric,symm u (G u)]
    have e : inner (G u) v + inner (G u) v/c * inner (G u) u = inner (G u) v/c := by
      field_simp
      unfold c;ring
    rw [e,add_sub_cancel_right]
  · change tr (G + c⁻¹ • beam (G u)) = tr G + inner (G u) (G u) / c
    rw [←beam_trace (G u)]
    simp only [tr,LinearMap.add_apply,LinearMap.smul_apply,add_left,scale_left,sum_add_distrib,
      ←mul_sum,div_eq_inv_mul]

end ParityComposition.Barrier
