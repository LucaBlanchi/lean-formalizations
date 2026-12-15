module

public import Matrices.SplitCount
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.GCongr

@[expose] public section


namespace Matrices
open Finset Real

/-- At each radius where the bounds for the split degrees hold, the
noncyclic count gains a factor of the radius. -/
theorem defect_estimate (n m : ℕ) (b : Body) {T C : ℝ} (hT : 2 ≤ T) (hC : 0 ≤ C)
    (bounds : ∀ k ∈ Icc 2 (n+1-2),
      (splitDegreeCount (n+1) k (n+1-k) b (2*T) : ℝ) ≤
        C * (2*T)^((n+1)^2 - k*(n+1-k)) * log (2*T)) :
    (defectCount n m b T : ℝ) ≤
      (4 * ((Icc 2 (n+1-2)).card : ℝ) * C * 2^((n+1)^2 - 2*(n+1-2))) *
        T^((n+1)^2+3-2*(n+1)) * log T := by
  let d := (n+1)^2 - 2*(n+1-2)
  have ht : 1 ≤ T := by linarith
  have ht' : 1 ≤ 2*T := by linarith
  have hf : T ≤ 2*(⌊T⌋.toNat : ℝ) := by
    have h : (⌊T⌋ : ℝ) ≤ (⌊T⌋.toNat : ℝ) := by exact_mod_cast Int.self_le_toNat _
    linarith [Int.lt_floor_add_one T]
  have hl : log (2*T) ≤ 2 * log T := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) hT]
  have he : d = ((n+1)^2+3-2*(n+1))+1 ∨ n = 0 := by
    unfold d
    have : 2*(n+1) ≤ (n+1)^2+1 := by nlinarith
    omega
  have aux : (defectCount n m b T : ℝ) * (⌊T⌋.toNat : ℝ) ≤
      ((Icc 2 (n+1-2)).card : ℝ) * (C * (2*T)^d * (2 * log T)) := by
    have H := Nat.cast_le (α := ℝ) |>.mpr (defect_le_sum n m b T)
    rw [Nat.cast_mul, Nat.cast_sum] at H
    refine H.trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro k hk
    refine (bounds k hk).trans ?_
    have hlog := Real.log_nonneg ht'
    have hpow : (n+1)^2-k*(n+1-k) ≤ d := Nat.sub_le_sub_left (split_product_lower hk) _
    gcongr
  apply le_of_mul_le_mul_right _ (show 0 < T by linarith)
  calc
    _ ≤ (defectCount n m b T : ℝ) * (2*(⌊T⌋.toNat : ℝ)) := by gcongr
    _ = 2 * ((defectCount n m b T : ℝ) * (⌊T⌋.toNat : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left aux (by norm_num)
    _ = _ := by
      rcases he with he | rfl
      · rw [mul_pow, he]
        unfold d at he
        rw [he, pow_succ, pow_succ]
        ring
      · simp
end Matrices
