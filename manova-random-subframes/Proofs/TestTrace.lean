module

public import Proofs.Average
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace ManovaMoments
open scoped ComplexOrder ComplexConjugate
open Matrix Finset Function

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {p : ℝ} {R : Mat κ}

omit [DecidableEq κ] in
theorem rt_sub (R S : Mat κ) : rt (R-S) = rt R - rt S := by simp [rt]
omit [DecidableEq κ] in
theorem rt_add (R S : Mat κ) : rt (R+S) = rt R + rt S := by simp [rt]
omit [DecidableEq κ] in
theorem rt_smul (t : ℝ) (R : Mat κ) : rt ((t:ℂ) • R) = t * rt R := by
  simp [rt,trace_smul,Complex.mul_re]
theorem rt_one (κ : Type) [Fintype κ] [DecidableEq κ] : rt (1:Mat κ) = Fintype.card κ := by
  simp [rt]

theorem E_active (p : ℝ) (f : Bits ι → ℂ) (i : ι) :
    E p (fun b => (f b * bit 0 (b i)).re) =
    p * E p (fun b => (f (update b i true)).re) := by
  rw [←E_smooth p i,←E_mul]
  simp [bit]

theorem trace_mask (B : Matrix κ ι ℂ) (b : Bits ι) (h : R.IsHermitian) :
    ∑ i, (coord (R*B) (W B b) B i * bit 0 (b i)).re = rt R - rt (R*W B b) := by
  have he : R - R * W B b = R * W B b * B * mask 0 b * Bᴴ := by
    have hu := congrArg (fun M => R * M) (W_right B b)
    simp only [ridge,Matrix.mul_one,Matrix.mul_add,←Matrix.mul_assoc] at hu
    exact sub_eq_of_eq_add' hu.symm
  rw [←rt_sub,he,rt,trace_mul_comm,←Complex.re_sum]
  have hr : Bᴴ * (R * W B b * B * mask 0 b) = (R*B)ᴴ * W B b * B * mask 0 b := by
    rw [conjTranspose_mul,h.eq];simp only [Matrix.mul_assoc]
  rw [hr]
  simp only [trace,Matrix.diag_apply,mask,mul_diagonal,coord]

theorem cross_trace (B : Matrix κ ι ℂ) (p : ℝ) (h : R.IsHermitian) :
    p * cross p B (R*B) = rt R - rt (R*T p B) := by
  rw [T_rt,← E_const ι p (rt R),←E_sub]
  simp_rw [←trace_mask B _ h]
  rw [E_sum,cross,Finset.mul_sum]
  exact sum_congr rfl fun i _ => (E_active p (fun b => coord (R*B) (W B b) B i) i).symm

theorem self_trace (B : Matrix κ ι ℂ) (p : ℝ) :
    p*cross p B B = Fintype.card κ - rt (T p B) := by
  simpa only [Matrix.one_mul,rt_one] using cross_trace B p (isHermitian_one (n:=κ) (α:=ℂ))

end ManovaMoments
