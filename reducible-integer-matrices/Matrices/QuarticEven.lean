module

public import Matrices.AlternatingPfaffian
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

namespace Matrices
open Matrix Polynomial

def quarticPf (B : IntSquare 4) : ℤ :=
  pfaffianSix (-B 3 0) (B 2 0) (-B 3 1) (B 2 1) (B 2 2+B 3 3)
    (-B 1 0) (-B 3 2) (-B 1 1-B 3 3) (-B 1 2) (B 1 1+B 2 2)
    (B 2 3) (-B 1 3) (B 0 1) (B 0 2) (B 0 3)

theorem quarticWedge_det (B : IntSquare 4) : (quarticWedge B).det = quarticPf B ^ 2 := by
  unfold quarticWedge quarticPf
  rw [alternatingSix_det]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem quartic_odd_part {B : IntSquare 4} (hb : B.trace = 0) (t : ℤ) :
    B.charpoly.eval (-t) - B.charpoly.eval t = 2*t*quarticPf B := by
  simp [Matrix.trace, Fin.sum_univ_succ] at hb
  have h00 : B 0 0 = -B 1 1 - B 2 2 - B 3 3 := by linarith
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly, detFour_eq, detFour_eq]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,h00]
  norm_num
  unfold detFour detThree quarticPf pfaffianSix
  ring

theorem quartic_even_iff {B : IntSquare 4} (hb : B.trace = 0) :
    B.charpoly.comp (-X) = B.charpoly ↔ (quarticWedge B).det = 0 := by
  rw [quarticWedge_det, sq_eq_zero_iff]
  constructor
  · intro h
    have hh := congrArg (Polynomial.eval (1:ℤ)) h
    simp [Polynomial.eval_comp] at hh
    linarith [quartic_odd_part hb 1]
  · intro h
    apply Polynomial.funext
    intro t
    simp only [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
    exact sub_eq_zero.mp (by rw [quartic_odd_part hb t,h,mul_zero])

end Matrices
