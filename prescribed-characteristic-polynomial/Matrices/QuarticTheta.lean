module

public import Matrices.AlternatingLower

@[expose] public section

namespace Matrices
open Filter
noncomputable section

theorem intInterval_card_bound {x : ℝ} (hx : 1 ≤ x) :
    x ≤ ((intInterval x).card : ℝ) ∧ ((intInterval x).card : ℝ) ≤ 3*x := by
  have hh : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr (by linarith)
  rw [intInterval,Int.card_Icc,← Int.cast_natCast (R := ℝ),Int.toNat_of_nonneg (by omega)]
  push_cast
  constructor <;> linarith [Int.floor_le x,Int.lt_floor_add_one x]

theorem centeredEvenFamily_isTheta (b : Body) :
    (fun T => ((centeredEvenFamily b T).card : ℝ)) =Θ[atTop] (fun T : ℝ => T^13) := by
  constructor
  · refine Asymptotics.IsBigO.of_bound (alternatingSixConstant*16^12*12) ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with T ht
    have hc := Nat.cast_le (α := ℝ) |>.mpr (centeredEvenFamily_upper b T)
    rw [Nat.cast_mul] at hc
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (by positivity)]
    refine hc.trans ((mul_le_mul (singularAlternating_upper (show 1 ≤ 16*T by linarith))
      (intInterval_card_bound (show 1 ≤ 4*T by linarith)).2 (Nat.cast_nonneg _)
      ((Nat.cast_nonneg _).trans (singularAlternating_upper (show 1 ≤ 16*T by linarith)))).trans_eq ?_)
    ring
  · refine Asymptotics.IsBigO.of_bound (16^13 * alternatingLowerConstant) ?_
    filter_upwards [eventually_ge_atTop (1024:ℝ)] with T ht
    have hc := Nat.cast_le (α := ℝ) |>.mpr (centeredEvenFamily_lower b T)
    rw [Nat.cast_mul] at hc
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hl := singularAlternating_lower (show 64 ≤ T/16 by linarith)
    have hi := (intInterval_card_bound (show 1 ≤ T/16 by linarith)).1
    have hm := mul_le_mul hl hi (by positivity) ((by positivity : 0 ≤ (T/16)^12).trans hl)
    have hz : 0 ≤ alternatingLowerConstant := by unfold alternatingLowerConstant; positivity
    calc
      _ = 16^13 * ((T/16)^12 * (T/16)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 16^13)).trans
        (by rw [mul_assoc alternatingLowerConstant,← mul_assoc]
            exact mul_le_mul_of_nonneg_left hc (by positivity))

end
end Matrices
