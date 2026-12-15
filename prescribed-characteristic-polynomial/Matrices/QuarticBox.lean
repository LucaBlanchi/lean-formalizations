module

public import Matrices.QuarticCenter

@[expose] public section

namespace Matrices
open Matrix

def IntEntryBound {n : ℕ} (T : ℝ) (A : IntSquare n) : Prop :=
  ∀ i j, |(A i j : ℝ)| ≤ T

theorem quartic_trace_le {A : IntSquare 4} {T : ℝ} (ha : IntEntryBound T A) :
    |(A.trace : ℝ)| ≤ 4*T := by
  simp [Matrix.trace, Fin.sum_univ_succ]
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp (ha 0 0), abs_le.mp (ha 1 1),
    abs_le.mp (ha 2 2), abs_le.mp (ha 3 3)]

theorem quarticCenter_bound {A : IntSquare 4} {T : ℝ} (ha : IntEntryBound T A) :
    IntEntryBound (8*T) (quarticCenter A) := by
  intro i j
  simp only [quarticCenter,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,one_apply]
  split <;> simp only [mul_zero,mul_one,sub_zero,Int.cast_sub,Int.cast_mul,Int.cast_ofNat] <;>
    apply abs_le.mpr <;> constructor <;>
      linarith [abs_le.mp (ha i j), abs_le.mp (quartic_trace_le ha)]

theorem quarticWedge_bound {A : IntSquare 4} {T : ℝ} (ha : IntEntryBound T A) :
    IntEntryBound (2*T) (quarticWedge A) := by
  have ht := (abs_nonneg _).trans (ha 0 0)
  have he (i j) := (ha i j).trans (show T ≤ 2*T by linarith)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [quarticWedge,alternatingSix] <;>
    first | exact he _ _ | linarith | (apply abs_le.mpr; constructor <;> linarith [abs_le.mp (ha 1 1), abs_le.mp (ha 2 2), abs_le.mp (ha 3 3)])

theorem quarticLift_bound {A : IntSquare 6} {T : ℝ} (ha : IntEntryBound T A) :
    IntEntryBound (3*T) (quarticLift A) := by
  have ht := (abs_nonneg _).trans (ha 0 0)
  have he (i j) : 2*|(A i j : ℝ)| ≤ 3*T := by linarith [ha i j]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [quarticLift,abs_mul] <;>
    first | exact he _ _ | (apply abs_le.mpr; constructor <;> linarith [abs_le.mp (ha 0 5), abs_le.mp (ha 1 4), abs_le.mp (ha 2 3)])

theorem quarticTranslate_bound {A : IntSquare 6} {T : ℝ} (ha : IntEntryBound T A)
    {t : ℤ} (ht : |(t:ℝ)| ≤ T) :
    IntEntryBound (4*T) (quarticTranslate (quarticLift A) t) := by
  intro i j
  simp only [quarticTranslate,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,one_apply]
  split <;> simp only [mul_zero,mul_one,add_zero,Int.cast_add] <;>
    apply abs_le.mpr <;> constructor <;>
      linarith [abs_le.mp (quarticLift_bound ha i j), abs_le.mp ht]

end Matrices
