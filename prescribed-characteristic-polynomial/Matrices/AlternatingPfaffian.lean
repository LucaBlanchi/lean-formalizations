module

public import Matrices.QuarticWedge
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

namespace Matrices
open Matrix

def pfaffianSix (a b c d e f g h i j k l m n p : ℤ) :=
  a*(j*p-k*n+l*m)-b*(g*p-h*n+i*m)+c*(f*p-h*l+i*k)-
    d*(f*n-g*l+i*j)+e*(f*m-g*k+h*j)

def detThree (a b c d e f g h i : ℤ) :=
  a*e*i-a*f*h-b*d*i+b*f*g+c*d*h-c*e*g

theorem detThree_eq (A : IntSquare 3) : A.det =
    detThree (A 0 0) (A 0 1) (A 0 2) (A 1 0) (A 1 1) (A 1 2) (A 2 0) (A 2 1) (A 2 2) :=
  Matrix.det_fin_three A

def detFour (x00 x01 x02 x03 x10 x11 x12 x13 x20 x21 x22 x23 x30 x31 x32 x33 : ℤ) : ℤ :=
  (-1)^0 * x00 * detThree x11 x12 x13 x21 x22 x23 x31 x32 x33 +
  (-1)^1 * x01 * detThree x10 x12 x13 x20 x22 x23 x30 x32 x33 +
  (-1)^2 * x02 * detThree x10 x11 x13 x20 x21 x23 x30 x31 x33 +
  (-1)^3 * x03 * detThree x10 x11 x12 x20 x21 x22 x30 x31 x32

theorem detFour_eq (A : IntSquare 4) : A.det = detFour
    (A 0 0) (A 0 1) (A 0 2) (A 0 3)
    (A 1 0) (A 1 1) (A 1 2) (A 1 3)
    (A 2 0) (A 2 1) (A 2 2) (A 2 3)
    (A 3 0) (A 3 1) (A 3 2) (A 3 3) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,detThree_eq,add_zero,← add_assoc]
  rfl

def detFive (x00 x01 x02 x03 x04 x10 x11 x12 x13 x14 x20 x21 x22 x23 x24 x30 x31 x32 x33 x34 x40 x41 x42 x43 x44 : ℤ) : ℤ :=
  (-1)^0 * x00 * detFour x11 x12 x13 x14 x21 x22 x23 x24 x31 x32 x33 x34 x41 x42 x43 x44 +
  (-1)^1 * x01 * detFour x10 x12 x13 x14 x20 x22 x23 x24 x30 x32 x33 x34 x40 x42 x43 x44 +
  (-1)^2 * x02 * detFour x10 x11 x13 x14 x20 x21 x23 x24 x30 x31 x33 x34 x40 x41 x43 x44 +
  (-1)^3 * x03 * detFour x10 x11 x12 x14 x20 x21 x22 x24 x30 x31 x32 x34 x40 x41 x42 x44 +
  (-1)^4 * x04 * detFour x10 x11 x12 x13 x20 x21 x22 x23 x30 x31 x32 x33 x40 x41 x42 x43

theorem detFive_eq (A : IntSquare 5) : A.det = detFive
    (A 0 0) (A 0 1) (A 0 2) (A 0 3) (A 0 4)
    (A 1 0) (A 1 1) (A 1 2) (A 1 3) (A 1 4)
    (A 2 0) (A 2 1) (A 2 2) (A 2 3) (A 2 4)
    (A 3 0) (A 3 1) (A 3 2) (A 3 3) (A 3 4)
    (A 4 0) (A 4 1) (A 4 2) (A 4 3) (A 4 4) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,detFour_eq,add_zero,← add_assoc]
  rfl

def detSix (x00 x01 x02 x03 x04 x05 x10 x11 x12 x13 x14 x15 x20 x21 x22 x23 x24 x25 x30 x31 x32 x33 x34 x35 x40 x41 x42 x43 x44 x45 x50 x51 x52 x53 x54 x55 : ℤ) : ℤ :=
  (-1)^0 * x00 * detFive x11 x12 x13 x14 x15 x21 x22 x23 x24 x25 x31 x32 x33 x34 x35 x41 x42 x43 x44 x45 x51 x52 x53 x54 x55 +
  (-1)^1 * x01 * detFive x10 x12 x13 x14 x15 x20 x22 x23 x24 x25 x30 x32 x33 x34 x35 x40 x42 x43 x44 x45 x50 x52 x53 x54 x55 +
  (-1)^2 * x02 * detFive x10 x11 x13 x14 x15 x20 x21 x23 x24 x25 x30 x31 x33 x34 x35 x40 x41 x43 x44 x45 x50 x51 x53 x54 x55 +
  (-1)^3 * x03 * detFive x10 x11 x12 x14 x15 x20 x21 x22 x24 x25 x30 x31 x32 x34 x35 x40 x41 x42 x44 x45 x50 x51 x52 x54 x55 +
  (-1)^4 * x04 * detFive x10 x11 x12 x13 x15 x20 x21 x22 x23 x25 x30 x31 x32 x33 x35 x40 x41 x42 x43 x45 x50 x51 x52 x53 x55 +
  (-1)^5 * x05 * detFive x10 x11 x12 x13 x14 x20 x21 x22 x23 x24 x30 x31 x32 x33 x34 x40 x41 x42 x43 x44 x50 x51 x52 x53 x54

theorem detSix_eq (A : IntSquare 6) : A.det = detSix
    (A 0 0) (A 0 1) (A 0 2) (A 0 3) (A 0 4) (A 0 5)
    (A 1 0) (A 1 1) (A 1 2) (A 1 3) (A 1 4) (A 1 5)
    (A 2 0) (A 2 1) (A 2 2) (A 2 3) (A 2 4) (A 2 5)
    (A 3 0) (A 3 1) (A 3 2) (A 3 3) (A 3 4) (A 3 5)
    (A 4 0) (A 4 1) (A 4 2) (A 4 3) (A 4 4) (A 4 5)
    (A 5 0) (A 5 1) (A 5 2) (A 5 3) (A 5 4) (A 5 5) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,detFive_eq,add_zero,← add_assoc]
  rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem alternatingSix_det (a b c d e f g h i j k l m n p : ℤ) :
    (alternatingSix a b c d e f g h i j k l m n p).det =
      pfaffianSix a b c d e f g h i j k l m n p ^ 2 := by
  rw [detSix_eq]
  simp [alternatingSix]
  unfold detSix detFive detFour detThree pfaffianSix
  ring

end Matrices
