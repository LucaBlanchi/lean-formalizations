module

public import Proofs.FlowDisk
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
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

def lin (γ p : ℝ) (u : ℂ) := 1+((p:ℂ)-γ)*u
def quad (p : ℝ) (u : ℂ) := (1-p)*u
def disc (γ p : ℝ) (u : ℂ) := lin γ p u ^ 2 + 4*γ*quad p u
def den (γ p : ℝ) (u : ℂ) := lin γ p u + disc γ p u ^ (2⁻¹:ℂ)
def branch (γ p : ℝ) (u : ℂ) := 2*γ/den γ p u

theorem quad_law (hu : 1+u*e ≠ 0) :
    Law γ p u e ↔ lin γ p u * e + quad p u * e^2 = γ := by
  rw [Law,←sub_eq_iff_eq_add',eq_div_iff hu]
  unfold lin quad
  constructor <;> intro h <;> linear_combination -h

theorem lin_le (hg : Density γ) (hp : Density p) (hu : ‖u‖≤1/32) :
    ‖lin γ p u-1‖ ≤ 1/32 := by
  rw [lin,add_sub_cancel_left,←Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr
    ⟨by linarith [hp.1,hg.2],by linarith [hg.1,hp.2]⟩)).trans hu

theorem quad_le (hp : Density p) (hu : ‖u‖≤1/32) : ‖quad p u‖ ≤ 1/32 := by
  rw [quad,←Complex.ofReal_one,←Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hp.2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hp.1])).trans hu

theorem disc_le (hg : Density γ) (hp : Density p) (hu : ‖u‖≤1/32) :
    ‖disc γ p u-1‖ ≤ 1/2 := by
  have hh := lin_le hg hp hu
  have he : ‖lin γ p u + 1‖ ≤ 3 := by
    refine (norm_add_le ..).trans ?_
    have hw := norm_le_norm_sub_add (lin γ p u) 1
    rw [norm_one] at hw ⊢
    linarith
  rw [disc,add_sub_right_comm,show lin γ p u ^ 2 - 1 =
    (lin γ p u-1)*(lin γ p u+1) by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hg.1]
  norm_num
  have hq := quad_le hp hu
  calc
    _ ≤ 1/32*3+4*1*(1/32:ℝ) := by gcongr; exact hg.2
    _ ≤ _ := by norm_num

end Flow

end ManovaMoments
