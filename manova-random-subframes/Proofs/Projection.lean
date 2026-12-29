module

public import Proofs.Rigidity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {u : ℝ} {P : Mat ι}

structure Projection (P : Mat ι) : Prop where
  star : Pᴴ=P
  idem : P*P=P

def fix (P : Mat ι) (u : ℝ) (b : Bits ι) :=
  (1:Mat ι)+(u:ℂ) • (P * mask 0 b * P)
def Y (P : Mat ι) (u : ℝ) (b : Bits ι) := P * (fix P u b)⁻¹ * P

namespace Projection
variable (h : Projection P)
include h

theorem fix_pos (hu : 0 ≤ u) (b : Bits ι) : PosDef (fix P u b) := by
  apply PosDef.one.add_posSemidef
  apply PosSemidef.smul _ (by exact_mod_cast hu : (0:ℂ) ≤ u)
  nth_rw 2 [←h.star]
  apply PosSemidef.mul_mul_conjTranspose_same
  refine posSemidef_diagonal_iff.mpr fun i => ?_
  cases b i <;> simp [bit]

theorem y_pos (hu : 0 ≤ u) (b : Bits ι) : PosSemidef (Y P u b) := by
  unfold Y
  nth_rw 3 [←h.star]
  exact (h.fix_pos hu b).inv.posSemidef.mul_mul_conjTranspose_same _

theorem y_left (hu : 0 ≤ u) (b : Bits ι) :
    Y P u b + (u:ℂ) • (P * mask 0 b * Y P u b) = P := by
  have he := Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (h.fix_pos hu b).isUnit)
  have he' := congrArg (fun Z => P * Z * P) he
  rw [mul_one,h.idem] at he'
  change P * (fix P u b * _) * P = P at he'
  have hh : P * fix P u b = P+(u:ℂ) • (P * mask 0 b * P) := by
    rw [fix,mul_add,mul_one,Matrix.mul_smul,←Matrix.mul_assoc,←Matrix.mul_assoc,h.idem]
  rw [←Matrix.mul_assoc P,hh,add_mul,add_mul,Matrix.smul_mul,Matrix.smul_mul] at he'
  simpa only [Y,Matrix.mul_assoc] using he'

theorem py (u : ℝ) (b : Bits ι) : P * Y P u b = Y P u b := by
  rw [Y,←Matrix.mul_assoc,←Matrix.mul_assoc,h.idem]
theorem yp (u : ℝ) (b : Bits ι) : Y P u b * P = Y P u b := by
  rw [Y,Matrix.mul_assoc _ P,h.idem]

theorem yy (hu : 0 ≤ u) (b : Bits ι) :
    Y P u b * Y P u b + (u:ℂ) • (Y P u b * mask 0 b * Y P u b) = Y P u b := by
  have he := congrArg (fun Z => Y P u b * Z) (h.y_left hu b)
  change Y P u b * (_ + _) = Y P u b * P at he
  rw [mul_add,Matrix.mul_smul,←Matrix.mul_assoc (Y _ _ _) (P * _),←Matrix.mul_assoc (Y _ _ _) P,
    h.yp] at he
  exact he

theorem row_sum (hu : 0 ≤ u) (b : Bits ι) (i : ι) :
    ∑ j, ‖Y P u b i j‖^2 ≤ (Y P u b i i).re := by
  let Z := Y P u b
  have hz : Zᴴ = Z := (h.y_pos hu b).isHermitian.eq
  have hh : PosSemidef ((u:ℂ) • (Z * mask 0 b * Z)) := by
    apply PosSemidef.smul _ (by exact_mod_cast hu : (0:ℂ) ≤ u)
    nth_rw 2 [←hz]
    apply PosSemidef.mul_mul_conjTranspose_same
    refine posSemidef_diagonal_iff.mpr fun j => ?_
    cases b j <;> simp [bit]
  rw [eq_sub_of_add_eq' (h.yy hu b)] at hh
  have hx := (Complex.nonneg_iff.mp (hh.diag_nonneg (i:=i))).1
  rw [Matrix.sub_apply,Complex.sub_re,sub_nonneg] at hx
  refine le_trans (le_of_eq ?_) hx
  rw [show Y P u b * Y P u b = Z * Zᴴ by rw [hz]]
  simp only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,Complex.mul_conj,Complex.re_sum,
    Complex.ofReal_re,Complex.sq_norm,Z]

theorem y_diag (hu : 0 ≤ u) (b : Bits ι) (i : ι) :
    0 ≤ (Y P u b i i).re ∧ (Y P u b i i).re ≤ 1 := by
  have he := (single_le_sum (f:=fun j => ‖Y P u b i j‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans (h.row_sum hu b i)
  constructor
  · exact (sq_nonneg _).trans he
  nlinarith [Complex.re_le_norm (Y P u b i i)]

end Projection
end ManovaMoments
