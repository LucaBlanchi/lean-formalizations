module

public import Proofs.FlowBranch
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

theorem branch_law (hg : Density γ) (hp : Density p) (hu : ‖u‖≤1/32) :
    Law γ p u (branch γ p u) := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_le (den_large hg hp hu))
  rw [quad_law (disk_first hp hu (branch_le hg hp hu)).1,branch]
  field_simp
  have hh := cpow_sq (disc γ p u)
  unfold den
  have hd : disc γ p u = lin γ p u^2 + 4*γ*quad p u := rfl
  linear_combination -γ*hh - γ*hd

theorem uniqueness (hg : Density γ) (hp : Density p) (hu : ‖u‖≤1/32)
    (he : ‖e‖ ≤ 2) (ht : ‖t‖ ≤ 2) (hl : Law γ p u e) (hr : Law γ p u t) :
    e = t := by
  have ha := (quad_law (disk_first hp hu he).1).mp hl
  have hb := (quad_law (disk_first hp hu ht).1).mp hr
  have hh : (e-t)*(lin γ p u + quad p u*(e+t)) = 0 := by linear_combination ha-hb
  have hs : ‖quad p u*(e+t)‖ ≤ 1/8 := by
    rw [norm_mul]
    have hn : ‖e+t‖ ≤ 4 := (norm_add_le ..).trans (by linarith)
    have hq := quad_le hp hu
    calc
      _ ≤ (1:ℝ)/32*4 := by gcongr
      _ ≤ _ := by norm_num
  have hn : 0 < (lin γ p u + quad p u*(e+t)).re := by
    have hh' := Complex.re_le_norm (-(quad p u*(e+t)))
    rw [Complex.neg_re,norm_neg] at hh'
    rw [Complex.add_re]
    linarith only [hs,hh',re_large (lin_le hg hp hu)]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (fun h => by simp [h] at hn))

end Flow

end ManovaMoments
