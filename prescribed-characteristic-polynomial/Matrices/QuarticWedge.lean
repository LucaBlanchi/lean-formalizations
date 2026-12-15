module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Integral coordinates for the exterior-square calculation of §9. -/
namespace Matrices
open Matrix

abbrev IntSquare (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

def AlternatingMatrix {n : ℕ} (A : IntSquare n) : Prop :=
  ∀ i j, A i j = -A j i

theorem AlternatingMatrix.diag {n : ℕ} {A : IntSquare n} (ha : AlternatingMatrix A)
    (i : Fin n) : A i i = 0 := by linarith [ha i i]

def alternatingSix (a b c d e f g h i j k l m n p : ℤ) : IntSquare 6 :=
  !![0, a, b, c, d, e;
    -a, 0, f, g, h, i;
    -b, -f, 0, j, k, l;
    -c, -g, -j, 0, m, n;
    -d, -h, -k, -m, 0, p;
    -e, -i, -l, -n, -p, 0]

theorem alternatingSix_alt (a b c d e f g h i j k l m n p : ℤ) :
    AlternatingMatrix (alternatingSix a b c d e f g h i j k l m n p) := by
  intro u v
  fin_cases u <;> fin_cases v <;> simp [alternatingSix]

theorem alternatingSix_eta {A : IntSquare 6} (ha : AlternatingMatrix A) :
    alternatingSix (A 0 1) (A 0 2) (A 0 3) (A 0 4) (A 0 5)
      (A 1 2) (A 1 3) (A 1 4) (A 1 5) (A 2 3) (A 2 4) (A 2 5)
      (A 3 4) (A 3 5) (A 4 5) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [alternatingSix,ha.diag] <;> exact (ha _ _).symm

/-- Coordinates of Jρ(B) in the order 01, 02, 03, 12, 13, 23 for trace-zero B. -/
def quarticWedge (B : IntSquare 4) : IntSquare 6 :=
  alternatingSix (-B 3 0) (B 2 0) (-B 3 1) (B 2 1) (B 2 2+B 3 3)
    (-B 1 0) (-B 3 2) (-B 1 1-B 3 3) (-B 1 2) (B 1 1+B 2 2)
    (B 2 3) (-B 1 3) (B 0 1) (B 0 2) (B 0 3)

/-- Twice the rational inverse. In particular, no lattice index estimate is needed. -/
def quarticLift (A : IntSquare 6) : IntSquare 4 :=
  !![-A 0 5 + A 1 4 - A 2 3, 2*A 3 4, 2*A 3 5, 2*A 4 5;
    -2*A 1 2, -A 1 4 + A 2 3 - A 0 5, -2*A 1 5, -2*A 2 5;
    2*A 0 2, 2*A 0 4, A 0 5 + A 2 3 + A 1 4, 2*A 2 4;
    -2*A 0 1, -2*A 0 3, -2*A 1 3, A 0 5 - A 1 4 - A 2 3]

theorem quarticWedge_alt (B : IntSquare 4) : AlternatingMatrix (quarticWedge B) :=
  by apply alternatingSix_alt

theorem quarticLift_trace (A : IntSquare 6) : (quarticLift A).trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_succ,quarticLift]
  ring

theorem quarticLift_wedge {B : IntSquare 4} (hb : B.trace = 0) :
    quarticLift (quarticWedge B) = (2:ℤ) • B := by
  simp [Matrix.trace, Fin.sum_univ_succ] at hb
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quarticLift,quarticWedge,alternatingSix] <;> linarith

theorem quarticWedge_lift {A : IntSquare 6} (ha : AlternatingMatrix A) :
    quarticWedge (quarticLift A) = (2:ℤ) • A := by
  rw [← alternatingSix_eta ha]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quarticLift,quarticWedge,alternatingSix] <;> ring

theorem quarticWedge_injective {A B : IntSquare 4} (ha : A.trace = 0) (hb : B.trace = 0)
    (he : quarticWedge A = quarticWedge B) : A = B := by
  have h := congrArg quarticLift he
  rw [quarticLift_wedge ha,quarticLift_wedge hb] at h
  ext i j
  exact mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) (congrArg (fun M => M i j) h)

theorem quarticLift_injective {A B : IntSquare 6} (ha : AlternatingMatrix A)
    (hb : AlternatingMatrix B) (he : quarticLift A = quarticLift B) : A = B := by
  have h := congrArg quarticWedge he
  rw [quarticWedge_lift ha,quarticWedge_lift hb] at h
  ext i j
  exact mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) (congrArg (fun M => M i j) h)

end Matrices
