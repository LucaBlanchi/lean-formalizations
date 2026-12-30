module

public import Proofs.FlowQuadratic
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

theorem cpow_sq (t : ℂ) : (t ^ (2⁻¹:ℂ))^2 = t := by
  rw [←Complex.cpow_mul_nat]
  norm_num

theorem re_large (h : ‖t-1‖≤K) : 1-K ≤ t.re := by
  rw [norm_sub_rev] at h
  have hh := (Complex.re_le_norm _).trans h
  rw [Complex.sub_re,Complex.one_re] at hh
  linarith

theorem cpow_diff (t : ℂ) : ‖t^(2⁻¹:ℂ)-1‖ ≤ ‖t-1‖ := by
  have he : 1 ≤ ‖t^(2⁻¹:ℂ)+1‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re,Complex.one_re,Complex.cpow_inv_two_re]
    exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hh := le_mul_of_one_le_right (norm_nonneg (t^(2⁻¹:ℂ)-1)) he
  rwa [←norm_mul,show (t^(2⁻¹:ℂ)-1)*(t^(2⁻¹:ℂ)+1) = (t^(2⁻¹:ℂ))^2-1 by ring,cpow_sq] at hh

theorem den_large (hg : Density γ) (hp : Density p) (hu : ‖u‖≤1/32) :
    1 ≤ ‖den γ p u‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [den,Complex.add_re]
  linarith only [re_large (lin_le hg hp hu),re_large ((cpow_diff _).trans (disc_le hg hp hu))]

theorem branch_le (hg : Density γ) (hp : Density p) (hu : ‖u‖≤1/32) :
    ‖branch γ p u‖ ≤ 2 := by
  rw [branch,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hg.1]
  refine (div_le_self (mul_nonneg (norm_nonneg _) hg.1) (den_large hg hp hu)).trans ?_
  norm_num;linarith [hg.2]

theorem analytic_branch (hg : Density γ) (hp : Density p) (hu : ‖u‖≤1/32) :
    AnalyticAt ℂ (branch γ p) u := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_le (den_large hg hp hu))
  have hs : disc γ p u ∈ Complex.slitPlane :=
    Or.inl (lt_of_lt_of_le (by norm_num) (re_large (disc_le hg hp hu)))
  have hd : AnalyticAt ℂ (disc γ p) u := by unfold disc lin quad;fun_prop
  have hl : AnalyticAt ℂ (lin γ p) u := by unfold lin;fun_prop
  exact analyticAt_const.div (hl.add (hd.cpow analyticAt_const hs)) hn

end Flow

end ManovaMoments
