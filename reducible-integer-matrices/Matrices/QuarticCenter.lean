module

public import Matrices.QuarticEven
public import Matrices.Region

@[expose] public section

namespace Matrices
open Matrix Polynomial

def quarticCenter (A : IntSquare 4) := (4 : ℤ) • A - A.trace • (1 : IntSquare 4)
def quarticTranslate (B : IntSquare 4) (t : ℤ) := B + t • (1 : IntSquare 4)

theorem quarticCenter_trace (A : IntSquare 4) : (quarticCenter A).trace = 0 := by
  rw [quarticCenter, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul]
  simp [mul_comm]

theorem quarticTranslate_trace {B : IntSquare 4} (hb : B.trace = 0) (t : ℤ) :
    (quarticTranslate B t).trace = 4*t := by
  rw [quarticTranslate, Matrix.trace_add, Matrix.trace_smul, hb]
  simp [mul_comm]

theorem quarticCenter_translate {B : IntSquare 4} (hb : B.trace = 0) (t : ℤ) :
    quarticCenter (quarticTranslate B t) = (4:ℤ) • B := by
  rw [quarticCenter, quarticTranslate_trace hb, quarticTranslate, smul_add, mul_smul]
  abel

theorem quarticWedge_scale (B : IntSquare 4) (t : ℤ) :
    quarticWedge (t • B) = t • quarticWedge B := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quarticWedge,alternatingSix] <;> ring

def CenteredEven (A : IntSquare 4) : Prop :=
  (quarticCenter A).charpoly.comp (-X) = (quarticCenter A).charpoly

theorem centeredEven_iff (A : IntSquare 4) :
    CenteredEven A ↔ (quarticWedge (quarticCenter A)).det = 0 :=
  quartic_even_iff (quarticCenter_trace A)

theorem centeredEven_lift {A : IntSquare 6} (ha : AlternatingMatrix A)
    (hd : A.det = 0) (t : ℤ) : CenteredEven (quarticTranslate (quarticLift A) t) := by
  rw [centeredEven_iff, quarticCenter_translate (quarticLift_trace A),
    quarticWedge_scale, quarticWedge_lift ha, Matrix.det_smul, Matrix.det_smul, hd, mul_zero,
    mul_zero]

theorem centeredEven_encode_inj {A B : IntSquare 4} (ht : A.trace = B.trace)
    (he : quarticWedge (quarticCenter A) = quarticWedge (quarticCenter B)) : A = B := by
  have hc := quarticWedge_injective (quarticCenter_trace A) (quarticCenter_trace B) he
  rw [quarticCenter, quarticCenter, ht] at hc
  replace hc := sub_left_inj.mp hc
  ext i j
  exact mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0) (congrArg (fun M => M i j) hc)

theorem centeredEven_decode_inj {A B : IntSquare 6} (ha : AlternatingMatrix A)
    (hb : AlternatingMatrix B) {s t : ℤ}
    (he : quarticTranslate (quarticLift A) s = quarticTranslate (quarticLift B) t) :
    A = B ∧ s = t := by
  have hc := congrArg Matrix.trace he
  rw [quarticTranslate_trace (quarticLift_trace A), quarticTranslate_trace (quarticLift_trace B)] at hc
  have hs := mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0) hc
  rw [hs, quarticTranslate, quarticTranslate] at he
  exact ⟨quarticLift_injective ha hb (add_right_cancel he),hs⟩

end Matrices
