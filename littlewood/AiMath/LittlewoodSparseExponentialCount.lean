module

public import AiMath.LittlewoodSparsePolynomialCount
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped BigOperators Classical

/-- An explicit small-support choice sufficient for Lemma 2.1. The generating
function, not an alphabet-size bound, gives a linear exponential rate. -/
theorem norm_sparse_polynomial_count_small_support (N s : ℕ) (hs : 1024*s ≤ N) :
    (Nat.card (NormSparsePolynomial N s):ℝ) ≤ Real.exp (1+(N:ℝ)/16) := by
  let t : ℝ := 255/256
  let y : ℝ := 1/65536
  let a : ℝ := 1+2*y*t/(1-t)
  have ht : 0 < t := by norm_num [t]
  have hy : 0 < y := by norm_num [y]
  have ha : 0 < a := by norm_num [a,t,y]
  have hcount := norm_sparse_polynomial_count N s t y ht (by norm_num [t]) hy (by norm_num [y])
  have hloga : Real.log a ≤ (255:ℝ)/32768 := by
    have h := Real.log_le_sub_one_of_pos ha
    norm_num [a,t,y] at h ⊢
    exact h
  have hlogt : -Real.log t ≤ (1:ℝ)/255 := by
    rw [← Real.log_inv]
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
    norm_num [t] at h ⊢
    exact h
  have hlogy : -Real.log y ≤ 16 := by
    have hid : y=((2:ℝ)^16)⁻¹ := by norm_num [y]
    rw [hid,Real.log_inv,Real.log_pow,neg_neg]
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢
    nlinarith
  calc
    (Nat.card (NormSparsePolynomial N s):ℝ) ≤ a^(N+1)/(t^(4*(N+1))*y^s) :=
      (le_div_iff₀ (by positivity)).mpr hcount
    _ = Real.exp ((N+1:ℝ)*Real.log a -
        ((4*(N+1):ℕ):ℝ)*Real.log t - (s:ℝ)*Real.log y) := by
      rw [Real.exp_sub,Real.exp_sub]
      simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
      rw [show (N+1:ℝ)*Real.log a = ((N+1:ℕ):ℝ)*Real.log a by push_cast; rfl,
        Real.exp_nat_mul,Real.exp_log ha]
      rw [show (4:ℝ)*(N+1)*Real.log t = ((4*(N+1):ℕ):ℝ)*Real.log t by push_cast; ring,
        Real.exp_nat_mul,Real.exp_log ht,Real.exp_nat_mul,Real.exp_log hy]
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hsR : (1024:ℝ)*s ≤ N := by exact_mod_cast hs
      have hA := mul_le_mul_of_nonneg_left hloga (show (0:ℝ)≤N+1 by positivity)
      have hT := mul_le_mul_of_nonneg_left hlogt (show (0:ℝ)≤4*(N+1) by positivity)
      have hY := mul_le_mul_of_nonneg_left hlogy (show (0:ℝ)≤s by positivity)
      push_cast
      nlinarith

#print axioms norm_sparse_polynomial_count_small_support
end AiMath.Littlewood
