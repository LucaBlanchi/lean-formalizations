module

public import Proofs.FlowIdentity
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

theorem kernel_Y (h : Coordinates γ p u e z) (hf : Projection P) (hu : IsUnit (base P u b)) :
    kernel P γ p z b * V γ p z b * Y P u b = (2*γ*lft γ p z) • P := by
  have hp : P * Y P u b = Y P u b := by
    rw [Y,←Matrix.mul_assoc,←Matrix.mul_assoc,hf.idem]
  rw [kernel_V h,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,
    V_formula h,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,hp]
  calc
    _ = (2*γ*lft γ p z) • (Y P u b + u • (P * mask 0 b * Y P u b)) := by
      unfold mid lft
      module
    _ = _ := by rw [left_y hf hu]

theorem formula (h : Coordinates γ p u e z) (hf : Projection P) (hu : IsUnit (base P u b))
    (hk : IsUnit (kernel P γ p z b)) :
    M P γ p z b = (lft γ p z*mid γ p z)⁻¹ • (V γ p z b * Y P u b * V γ p z b)
      - ((γ:ℂ)/mid γ p z) • V γ p z b := by
  have h1 : (lft γ p z*mid γ p z)⁻¹*(2*γ*lft γ p z) = (γ:ℂ)/mid γ p z*2 := by
    have := h.l
    have := h.d
    field_simp
  have h2 : (γ:ℂ)/mid γ p z*(2*(1-γ)*mid γ p z) = (scale γ:ℂ) := by
    have := h.d
    unfold scale;push_cast;field_simp
  apply hk.mul_right_inj.mp
  rw [M,Matrix.mul_smul,unit_right hk,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,
    ←Matrix.mul_assoc,←Matrix.mul_assoc,kernel_Y h hf hu,Matrix.smul_mul,smul_smul,h1,
    kernel_V h,smul_sub,smul_smul,smul_smul,h2,sub_sub_cancel]

theorem initial (hf : Projection P) (h : Good P γ 0 z C) :
    M P γ 0 z (fun _ => false) = off γ P := by
  have hd : mask 0 (fun _ : ι => false) = 0 := by simp [mask,bit]
  apply (h.unit (fun _ => false)).mul_right_inj.mp
  rw [M,Matrix.mul_smul,unit_right (h.unit _),kernel,hd,smul_zero,add_zero,source hf]


end Flow

end ManovaMoments
