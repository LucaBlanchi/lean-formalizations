module

public import Proofs.Scalar
public import Mathlib.RingTheory.Polynomial.ScaleRoots

/-! A monic quartic all of whose powers from the second on are strictly
positive throughout their support intervals. Dilation by scaleRoots will
let us handle whole finite families without changing the leading term. -/
@[expose] public noncomputable section
namespace PolyPowers
open Polynomial Finset Filter AMC

def Thick (P : ℤ[X]) := ∀ j ≤ P.natDegree, 0 < P.coeff j

lemma Thick.pos {P : ℤ[X]} (h : Thick P) : Pos P := by
  intro i
  rcases le_or_gt i P.natDegree with l|l
  · exact (h i l).le
  rw [coeff_eq_zero_of_natDegree_lt l]

lemma Thick.mul {P W : ℤ[X]} (h : Thick P) (k : Thick W) : Thick (P * W) := by
  intro i hi
  have hh : i ≤ P.natDegree + W.natDegree := hi.trans natDegree_mul_le
  rw [conv_range]
  refine lt_of_lt_of_le (b:=P.coeff (i-W.natDegree) * W.coeff (i-(i-W.natDegree))) ?_ ?_
  · exact mul_pos (h _ (by omega)) (k _ (by omega))
  · exact single_le_sum (f:=fun a => P.coeff a * W.coeff (i-a))
      (fun a _ => mul_nonneg (h.pos _) (k.pos _)) (mem_range.mpr (by omega))

def Q : ℤ[X] := 2+3*X-X^2+2*X^3+X^4

lemma q4 : Q.Monic ∧ Q.natDegree = 4 ∧ Q.coeff 2 = -1 := by
  have deg : Q.natDegree ≤ 4 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr ?_
    intro i hi
    rw [Q,show (2:ℤ[X])=C 2 by simp,coeff_add,coeff_add,coeff_sub,coeff_add,coeff_C,ite_eq_right (by omega)]
    norm_num [coeff_add,coeff_sub,coeff_natCast_mul,coeff_X_pow,coeff_X,
        show 1 ≠ i by omega,show i ≠ 2 by omega,
        show i ≠ 3 by omega,show i ≠ 4 by omega]
  have lead : Q.coeff 4 = 1 := by
    norm_num [Q,coeff_add,coeff_sub,coeff_natCast_mul,coeff_X_pow,coeff_X]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one 4 deg lead,
    le_antisymm deg (le_natDegree_of_ne_zero (by omega : Q.coeff 4 ≠ 0)),?_⟩
  norm_num [Q,coeff_add,coeff_sub,coeff_natCast_mul,coeff_X_pow,coeff_X]

set_option maxHeartbeats 800000 in
lemma thick2 : Thick (Q^2) := by
  intro j hj
  rw [natDegree_pow,q4.2.1] at hj
  have e : Q^2 = 4*X^0 + 12*X^1 + 5*X^2 + 2*X^3 + 17*X^4 + 2*X^5 + 2*X^6 + 4*X^7 + 1*X^8 := by unfold Q; ring
  rw [e]
  interval_cases j <;> norm_num [coeff_add,coeff_natCast_mul,coeff_X_pow,coeff_X]

set_option maxHeartbeats 800000 in
lemma thick3 : Thick (Q^3) := by
  intro j hj
  rw [natDegree_pow,q4.2.1] at hj
  have e : Q^3 = 8*X^0 + 36*X^1 + 42*X^2 + 15*X^3 + 63*X^4 + 75*X^5 + 2*X^6 + 48*X^7 + 33*X^8 + 5*X^9 + 9*X^10 + 6*X^11 + 1*X^12 := by unfold Q; ring
  rw [e]
  interval_cases j <;> norm_num [coeff_add,coeff_natCast_mul,coeff_X_pow,coeff_X]

lemma thick_pow (d : ℕ) (hd : 2 ≤ d) : Thick (Q^d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d ≤ 3
    · interval_cases d
      · exact thick2
      · exact thick3
    rw [show d = (d-2) + 2 by omega,pow_add]
    exact (ih (d-2) (by omega) (by omega)).mul thick2

end PolyPowers
