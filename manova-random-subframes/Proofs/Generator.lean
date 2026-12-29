module

public import Proofs.Evolve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {P : Mat ι} {u e s : ℝ}

def dormant (b : Bits ι) (i : ι) (x : ℝ) := if b i then 0 else x
def defect (Z : Mat ι) (e : ℝ) (b : Bits ι) :=
  ∑ i, dormant b i (((Z i i).re-e)^2)
def rate (Z : Mat ι) (u : ℝ) (b : Bits ι) (i : ι) := dormant b i (beta u (Z i i).re)
def correction (Z : Mat ι) (u e : ℝ) (b : Bits ι) (i : ι) :=
  dormant b i (beta u e - beta u (Z i i).re)
def diagonalError (Z : Mat ι) (u e : ℝ) (b : Bits ι) :=
  diagonal (fun i => (correction Z u e b i:ℂ)) * Z
def residue (Z : Mat ι) (u e : ℝ) (b : Bits ι) :=
  Z * diagonalError Z u e b

def alter (P : Mat ι) (u : ℝ) (b : Bits ι) (k i j : ι) :=
  Y P u (update b k true) i j - Y P u b i j

namespace Projection
variable (h : Projection P) (hu : 0 ≤ u)
include h hu

theorem flip (b : Bits ι) (k i j : ι) :
    alter P u b k i j = -(rate (Y P u b) u b k:ℂ)*(Y P u b i k * Y P u b k j) := by
  unfold alter rate dormant
  cases hbk : b k
  · have hh : update b k false = b := by nth_rw 1 [←hbk];rw [update_eq_self]
    have hx := h.y_update hu b i j k
    have hr := h.y_ratio hu b k j
    rw [hh] at hx hr
    rw [←neg_sub, hx]
    simp only [Bool.false_eq_true,ite_false,neg_mul,neg_inj]
    have he : (Y P u b k k).re = leave P u k b := by rw [leave,hh]
    have hg := (h.leave_range hu k b).1
    rw [he,beta,Complex.ofReal_div,hr]
    have ht : ((1+u*leave P u k b:ℝ):ℂ) ≠ 0 := by exact_mod_cast (by positivity : 1+u*leave P u k b ≠ 0)
    field_simp
  have hh : update b k true = b := by nth_rw 1 [←hbk];rw [update_eq_self]
  simp [hh]

theorem yy_entry (b : Bits ι) (i j : ι) :
    ∑ k, Y P u b i k * Y P u b k j +
      u*(Y P u b * mask 0 b * Y P u b) i j = Y P u b i j := by
  have he := congrArg (fun M => M i j) (h.yy hu b)
  simpa only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,←Matrix.mul_apply] using he

theorem transport_y (hs : s < 1) (e : ℝ) (b : Bits ι) (i j : ι) :
    ((1-s:ℝ):ℂ)*evolve P s u e b i j + ∑ k, alter P u b k i j =
      -(beta u e:ℂ)*Y P u b i j + residue (Y P u b) u e b i j := by
  set Z := Y P u b
  have hh : ∑ k, alter P u b k i j = -(beta u e:ℂ)*((∑ k, Z i k * Z k j) -
      (Z*mask 0 b*Z) i j) + residue Z u e b i j := by
    rw [residue,diagonalError,Matrix.mul_apply,Matrix.mul_apply,
      ←sum_sub_distrib,Finset.mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [h.flip hu,mask,mul_diagonal,diagonal_mul]
    change -(rate Z u b k:ℂ)*(Z i k*Z k j) = _
    cases hbk : b k <;> simp [correction,dormant,hbk,rate,bit]; ring
  have hq : (1-s) * slopeU s u e = beta u e*(1+u) := mul_div_cancel₀ _ (sub_pos.mpr hs).ne'
  have hq' := congrArg Complex.ofReal hq
  rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one] at hq'
  rw [hh,evolve,Matrix.smul_apply,smul_eq_mul,neg_mul,mul_neg,←mul_assoc,hq']
  change -(_ * _ * (Z * mask 0 b * Z) i j) + _ = _
  have hid := h.yy_entry hu b i j
  change (∑ k, Z i k * Z k j) + _ = Z i j at hid
  rw [←hid]
  unfold Z;ring

end Projection
end ManovaMoments
