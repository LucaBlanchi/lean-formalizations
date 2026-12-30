module

public import Proofs.FailureCheck
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Failure
open Filter Topology MeasureTheory
open scoped NNReal
theorem enumerate (n : ℕ) (f : Bits (Fin n) → ℤ) :
    sumBits n f = ∑ b, f b := by
  induction n with
  | zero =>
    rw [sumBits, Fintype.sum_unique]
    congr 1
  | succ n ih =>
    rw [sumBits, ih, ih, ←Equiv.sum_comp (Fin.consEquiv (n:=n) (fun _ => Bool)) f,
      Fintype.sum_prod_type, Fintype.sum_bool,add_comm]
    rfl

theorem det_pos (b : Bits Col) : 0 < det4 (M b) := by
  have h := checked.1
  rw [enumerate] at h
  have he := (sum_eq_zero_iff_of_nonneg (fun b _ => show 0 ≤ bad b from by
    unfold bad; split <;> simp)).mp h b (mem_univ _)
  by_contra ht
  simp [bad,ht] at he

theorem trace_bound (b : Bits Col) :
    (den:ℝ)*adjTrace (M b)/det4 (M b) < (upper b:ℝ)/scale := by
  have hd : (0:ℝ) < det4 (M b) := by exact_mod_cast det_pos b
  rw [div_lt_div_iff₀ hd (by norm_num [scale])]
  exact_mod_cast (Int.ediv_lt_iff_lt_mul (det_pos b)).mp (show
    den*adjTrace (M b)*scale / det4 (M b) < upper b from Int.lt_add_one_iff.mpr le_rfl)

theorem mass_pos (b : Bits Col) : 0 < massInt b := by
  have h (x : Bool) : 0 < likelihood x := by cases x <;> norm_num [likelihood,num,total]
  unfold massInt prod8
  repeat' first | apply mul_pos | apply h

theorem expected_bound :
    (∑ b : Bits Col, ((massInt b:ℝ)/total^8)*((den:ℝ)*adjTrace (M b)/det4 (M b))) <
      3992/3000 := by
  have ht : (0:ℝ) < total := by norm_num [total]
  have hs : (0:ℝ) < scale := by norm_num [scale]
  refine lt_trans (sum_lt_sum_of_nonempty (univ_nonempty) fun b _ =>
    mul_lt_mul_of_pos_left (trace_bound b)
      (div_pos (by exact_mod_cast mass_pos b) (pow_pos ht 8))) ?_
  simp_rw [div_mul_div_comm]
  rw [←sum_div,div_lt_div_iff₀ (by positivity) (by norm_num),mul_comm _ 3000,←mul_assoc]
  have h := checked.2
  rw [enumerate] at h
  exact_mod_cast h

end Failure

end ManovaMoments
