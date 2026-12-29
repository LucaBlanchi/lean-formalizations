module

public import Proofs.Leave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {u p e : ℝ} {P : Mat ι}

def plusRow (P : Mat ι) (p u : ℝ) : Mat ι :=
  of fun i j => mean p (fun b => Y P u (update b i true) i j)

def fac (p u e : ℝ) := 1+p*u/(1+(1-p)*u*e)
def residual (p u e : ℝ) := p*u/(1+(1-p)*u*e)*((1-p)*u)

theorem denom (hp : Density p) (hu : 0 ≤ u) (he : 0 ≤ e) : 0 < 1+(1-p)*u*e := by
  have := sub_nonneg.mpr hp.2;positivity

theorem fac_pos (hp : Density p) (hu : 0 ≤ u) (he : 0 ≤ e) : 0 < fac p u e := by
  have := denom hp hu he;have := hp.1;unfold fac;positivity

namespace Projection
variable (h : Projection P) (hu : 0 ≤ u)
include h hu

theorem bar_eq (p e : ℝ) :
    bar P p u = ((1+(1-p)*u*e:ℝ):ℂ) • plusRow P p u +
      (((1-p)*u:ℝ):ℂ) • drift P p u e := by
  ext i j
  simp only [bar,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,plusRow,drift,of_apply,←mean_mul,←mean_add]
  rw [←mean_smooth p i]
  congr 1;funext b
  rw [smooth,h.y_ratio hu b i j]
  push_cast;ring

theorem mean_identity (p : ℝ) : P = bar P p u + ((p*u:ℝ):ℂ) • (P * plusRow P p u) := by
  let A : Mat ι := of fun i j => mean p (fun b => bit 0 (b i)*Y P u b i j)
  have he : A = (p:ℂ) • plusRow P p u := by
    ext i j
    simp only [A,plusRow,of_apply,Matrix.smul_apply,smul_eq_mul,←mean_mul]
    rw [←mean_smooth p i]
    congr 1;funext b
    simp [smooth,bit]
  have hx : P = bar P p u + (u:ℂ) • (P * A) := by
    ext i j
    rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,←mean_const ι p (P i j)]
    simp only [bar,A,of_apply,←mean_mul]
    rw [←mean_sum,←mean_mul,←mean_add]
    congr 1;funext b
    have hh := congrArg (fun M => M i j) (h.y_left hu b)
    simpa only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply (M:=P),mask,diagonal_mul,mul_assoc]
      using hh.symm
  rw [he,Matrix.mul_smul,smul_smul,mul_comm (u:ℂ),←Complex.ofReal_mul] at hx
  exact hx

omit hu in
theorem mean_projected (p : ℝ) : P * bar P p u = bar P p u := by
  ext i j
  simp only [Matrix.mul_apply,bar,of_apply,←mean_mul]
  rw [←mean_sum]
  congr 1;funext b
  exact congrArg (fun M => M i j) (h.py u b)

theorem mean_residual (hp : Density p) (he : 0 ≤ e) :
    (fac p u e:ℂ) • bar P p u - P = (residual p u e:ℂ) • (P * drift P p u e) := by
  have hx := congrArg (fun M => P*M) (h.bar_eq hu p e)
  simp only [Matrix.mul_add,Matrix.mul_smul,h.mean_projected] at hx
  nth_rw 2 [h.mean_identity hu p]
  ext i j
  simp only [fac,residual,Complex.ofReal_add,Complex.ofReal_one,Matrix.smul_apply,Matrix.sub_apply,
    Matrix.add_apply,smul_eq_mul]
  have hd : ((1+(1-p)*u*e:ℝ):ℂ) ≠ 0 := by exact_mod_cast (denom hp hu he).ne'
  have hh := congrArg (fun M => M i j) hx
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at hh
  rw [hh,Complex.ofReal_mul (p*u/(1+(1-p)*u*e)),Complex.ofReal_div]
  rw [add_mul,one_mul,mul_add,←mul_assoc,div_mul_cancel₀ _ hd]
  ring

end Projection
end ManovaMoments
