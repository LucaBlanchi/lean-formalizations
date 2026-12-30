module

public import Proofs.FlowCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Flow
open Filter Topology Bias
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P A : Mat ι} {γ p s C K R a : ℝ} {e u z t : ℂ} {b : Bits ι}

def bounded (C : ℝ) (x : ℂ) := 1/C ≤ ‖x‖ ∧ ‖x‖ ≤ C

structure Safe (C γ p : ℝ) (u e z : ℂ) : Prop extends Coordinates γ p u e z where
  large : 2 ≤ C
  density : Density p
  aspect : 0 < γ
  aspect' : γ < 1
  small : ‖z‖ ≤ C
  size : ‖z‖ ≤ 4*‖u‖
  lb : bounded C (lft γ p z)
  rb : bounded C (rgt γ p z)
  db : bounded C (mid γ p z)
  tilt : ∀ s ∈ Set.Icc (0:ℝ) p, ∀ d, ‖tiltBit γ s (time p z s) d‖ ≤ 1 - scale γ/C

namespace Safe
variable (h : Safe C γ p u e z)
include h

theorem pos : 0 < C := lt_of_lt_of_le (by norm_num) h.large
theorem one : 1 ≤ C := le_trans (by norm_num) h.large

theorem good (hf : Projection P) (hq : p < 1) (hs : s∈Set.Icc (0:ℝ) p) :
    Good P γ s (time p z s) C := by
  have hc := h.pos
  have hs' : 0 < scale γ := by
    have := h.aspect
    have := sub_pos.mpr h.aspect'
    unfold scale;positivity
  have he (b : Bits ι) : IsUnit (kernel P γ s (time p z s) b) ∧
      ‖(kernel P γ s (time p z s) b)⁻¹‖ ≤ (scale γ/C)⁻¹ := by
    rw [reflects]
    apply mirror_inverse hf (by positivity)
    have hpos : 0 ≤ 1-scale γ/C := by
      rw [sub_nonneg,div_le_one hc]
      exact (scale_bounds ⟨h.aspect.le,h.aspect'.le⟩).2.trans h.one
    rw [l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg hpos]
    exact fun i => h.tilt _ hs _
  refine ⟨h.one,(time_norm hq hs.2).trans h.small,fun b => (he b).1,?_⟩
  intro b
  rw [M,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs']
  exact (mul_le_mul_of_nonneg_left (he b).2 hs'.le).trans_eq (by field_simp)

end Safe


end Flow

end ManovaMoments
