module

public import Proofs.FlowSafe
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

def base (P : Mat ι) (u : ℂ) (b : Bits ι) := 1 + u • (P * mask 0 b * P)
def Y (P : Mat ι) (u : ℂ) (b : Bits ι) := P * (base P u b)⁻¹ * P

theorem real_unit (h : Projection P) {v : ℝ} (hv : 0 ≤ v) (b : Bits ι) :
    IsUnit (base P v b) := (h.fix_pos hv b).isUnit

theorem disk_unit (h : Projection P) (hu : ‖u‖≤1/32) (b : Bits ι) :
    IsUnit (base P u b) := by
  rw [base,←sub_neg_eq_add]
  apply isUnit_one_sub_of_norm_lt_one
  have hp := projected h.star h.idem
  have hm := mask_bound (show Density 0 from ⟨le_rfl,zero_le_one⟩) b
  rw [norm_neg,norm_smul]
  have he : ‖P * mask 0 b * P‖ ≤ 1 :=
    (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hp).trans
      ((norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hm).trans hp)))
  exact (mul_le_of_le_one_right (norm_nonneg _) he).trans_lt (hu.trans_lt (by norm_num))

theorem left_y (h : Projection P) (hu : IsUnit (base P u b)) :
    Y P u b + u • (P * mask 0 b * Y P u b) = P := by
  have he := congrArg (fun Z => P * Z * P) (unit_right hu)
  rw [Matrix.mul_one,h.idem] at he
  change P * (base P u b * _) * P = P at he
  have hh : P * base P u b = P+u • (P * mask 0 b * P) := by
    rw [base,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,←Matrix.mul_assoc,←Matrix.mul_assoc,h.idem]
  rw [←Matrix.mul_assoc P,hh,Matrix.add_mul,Matrix.add_mul,
    Matrix.smul_mul,Matrix.smul_mul] at he
  simpa only [Y,Matrix.mul_assoc] using he

def w (γ p : ℝ) (z : ℂ) (d : Bool) :=
  if d then mid γ p z / rgt γ p z else 1

def V (γ p : ℝ) (z : ℂ) (b : Bits ι) := diagonal fun i => w γ p z (b i)

omit [Fintype ι] in
theorem kernel_simple (P : Mat ι) (γ p : ℝ) (z : ℂ) (b : Bits ι) :
    kernel P γ p z b = (2:ℂ) • P -
      (2*(1-γ):ℂ) • diagonal (fun i => mid γ p z - γ*z*bit 0 (b i)) := by
  rw [kernel,centreInv,mirror,mask_centre]
  have he : diagonal (fun i => mid γ p z - γ*z*bit 0 (b i)) =
      mid γ p z • (1:Mat ι) - (γ*z) • mask 0 b := by
    rw [←diagonal_one,mask,←diagonal_smul,←diagonal_smul,diagonal_sub];simp
  rw [he,mid,scale]
  push_cast
  module

omit [Fintype ι] in
theorem V_formula (h : Coordinates γ p u e z) (b : Bits ι) :
    V γ p z b = 1 + (γ*lft γ p z*u) • mask 0 b := by
  have he : mid γ p z = rgt γ p z + γ*z := by unfold mid rgt;ring
  have hv : mid γ p z / rgt γ p z = 1+γ*lft γ p z*u := by
    rw [div_eq_iff h.r,he]
    linear_combination γ*h.param
  unfold V
  rw [mask,←diagonal_smul,←diagonal_one,diagonal_add]
  congr 1;funext i
  cases hi : b i <;> simp [w,bit,hv,hi]

theorem kernel_V (h : Coordinates γ p u e z) (P : Mat ι) (b : Bits ι) :
    kernel P γ p z b * V γ p z b = (2:ℂ) • (P*V γ p z b) -
      (2*(1-γ)*mid γ p z) • (1:Mat ι) := by
  have he : diagonal (fun i => mid γ p z - γ*z*bit 0 (b i)) * V γ p z b =
      mid γ p z • (1:Mat ι) := by
    rw [V,diagonal_mul_diagonal,←diagonal_one,←diagonal_smul]
    congr 1;funext i
    have hh : mid γ p z - γ*z = rgt γ p z := by unfold mid rgt;ring
    cases hi : b i <;> simp [w,bit,hh,mul_div_cancel₀ _ h.r]
  rw [kernel_simple,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,he,smul_smul]


end Flow

end ManovaMoments
