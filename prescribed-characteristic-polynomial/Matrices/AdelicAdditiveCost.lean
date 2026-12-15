module

public import Matrices.AdelicAdditiveMeans

@[expose] public section

namespace Matrices
open NumberField MeasureTheory Filter
open scoped ENNReal
noncomputable section

theorem rectangularCost_log (k n a : ℕ) {A B T : ℝ} (hT : 1 ≤ T) :
    rectangularCost k n a A B T =
      rectangularCost k n a A B (Real.exp 1) * ENNReal.ofReal (Real.log T)^(6*k+1) := by
  have ht := Real.log_nonneg hT
  unfold rectangularCost
  rw [Real.log_exp,mul_one,mul_one, ENNReal.ofReal_mul' ht, mul_pow,
    ENNReal.ofReal_mul' (pow_nonneg ht _), ENNReal.ofReal_pow ht,pow_succ]
  ring

def chainConstant (n : ℕ) (A B : ℝ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (n+1), ∑ m ∈ Finset.range (n+1), ∑ a ∈ Finset.range (n+1),
    rectangularCost k m a A B (Real.exp 1)

theorem chainConstant_ne_top (n : ℕ) (A B : ℝ) : chainConstant n A B ≠ ∞ :=
  ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ =>
    ENNReal.sum_ne_top.mpr fun _ _ => rectangularCost_ne_top _ _ _ _ _ _

theorem rectangularCost_le_chain {k m a n : ℕ} (hk : k ≤ n) (hm : m ≤ n) (ha : a ≤ n)
    (A B : ℝ) {T : ℝ} (ht : Real.exp 1 ≤ T) :
    rectangularCost k m a A B T ≤
      chainConstant n A B * ENNReal.ofReal (Real.log T)^(6*n^2+1) := by
  have h1 : 1 ≤ T := (Real.one_le_exp_iff.mpr zero_le_one).trans ht
  rw [rectangularCost_log k m a h1]
  apply mul_le_mul'
  · unfold chainConstant
    apply le_trans _ (Finset.single_le_sum (f := fun k =>
      ∑ m ∈ Finset.range (n+1), ∑ a ∈ Finset.range (n+1),
        rectangularCost k m a A B (Real.exp 1)) (fun _ _ => bot_le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
    apply le_trans _ (Finset.single_le_sum (f := fun m =>
      ∑ a ∈ Finset.range (n+1), rectangularCost k m a A B (Real.exp 1)) (fun _ _ => bot_le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
    exact Finset.single_le_sum (f := fun a => rectangularCost k m a A B (Real.exp 1)) (fun _ _ => bot_le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ha))
  · apply pow_le_pow_right₀
    · exact ENNReal.one_le_ofReal.mpr ((Real.le_log_iff_exp_le (by linarith)).mpr ht)
    · exact Nat.add_le_add_right (Nat.mul_le_mul_left 6 (hk.trans (Nat.le_self_pow (by decide : 2 ≠ 0) n))) 1

def chainAllowance (n : ℕ) (L B : ℝ) :=
  chainConstant n L B + (1+ENNReal.ofReal (2*L))^(6*n^2+1)

theorem chainAllowance_ne_top (n : ℕ) (L B : ℝ) : chainAllowance n L B ≠ ∞ :=
  ENNReal.add_ne_top.mpr ⟨chainConstant_ne_top _ _ _, by finiteness⟩

def chainFactor (n : ℕ) (L B T : ℝ) :=
  chainAllowance n L B * ENNReal.ofReal (Real.log T)^(6*n^2+1)

theorem squareCost_le_chain {k m n : ℕ} (hk : k ≤ n) (hm : m ≤ n) {L : ℝ}
    (hL : 0 < L) (B : ℝ) {T : ℝ} (ht : Real.exp 1 ≤ T) :
    ENNReal.ofReal ((2*L*Real.log T)^(6*k*m)) ≤ chainFactor n L B T := by
  have ht1 : 1 ≤ Real.log T := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le ht)).mpr ht
  have ht0 : 0 ≤ Real.log T := by linarith
  have hp : 6*k*m ≤ 6*n^2+1 := by nlinarith [Nat.mul_le_mul hk hm]
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul' ht0,mul_pow]
  unfold chainFactor chainAllowance
  apply mul_le_mul'
  · apply le_trans _ (le_add_self)
    apply le_trans (pow_le_pow_left₀ bot_le le_add_self _)
    exact pow_le_pow_right₀ le_self_add hp
  · exact pow_le_pow_right₀ (ENNReal.one_le_ofReal.mpr ht1) hp

theorem rectangularCost_le_factor {k m a n : ℕ} (hk : k ≤ n) (hm : m ≤ n) (ha : a ≤ n)
    (L B : ℝ) {T : ℝ} (ht : Real.exp 1 ≤ T) :
    rectangularCost k m a L B T ≤ chainFactor n L B T :=
  (rectangularCost_le_chain hk hm ha L B ht).trans (mul_le_mul_left le_self_add _)

end
end Matrices
