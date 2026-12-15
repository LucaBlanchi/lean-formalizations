module

public import Matrices.CyclicCountUpper
public import Matrices.SplitUpper
public import Matrices.QuadraticLower
public import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section


namespace Matrices
open Filter Finset Real Asymptotics

/-- All primary powers in §4, summed over multiplicities. -/
theorem primary_error_upper (n : ℕ) (b : Body) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 2 ≤ T →
      (↑(∑ m ∈ Icc 2 ((n+1)/2), (defectCount n m b T + cyclicCount n m b T)) : ℝ) ≤
        C * T^((n+1)^2+3-2*(n+1)) * log T := by
  obtain ⟨A,hA,hdef⟩ := defectCount_upper n b
  choose D hD hd using fun m => cyclic_count_upper n m b
  let I := Icc 2 ((n+1)/2)
  refine ⟨∑ m ∈ I, (A+D (m-2)), sum_nonneg (fun _ _ => add_nonneg hA (hD _)), ?_⟩
  intro T hT
  rw [Nat.cast_sum, sum_mul, sum_mul]
  apply sum_le_sum
  intro m hm
  have hh := hd (m-2) hT
  rw [Nat.sub_add_cancel (mem_Icc.mp hm).1] at hh
  rw [Nat.cast_add, add_mul, add_mul]
  exact add_le_add (hdef hT m) hh

theorem large_splits_upper {n : ℕ} (hn : 4 ≤ n) (b : Body) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 2 ≤ T →
      (↑(∑ k ∈ Icc 3 (n/2), splitDegreeCount n k (n-k) b T) : ℝ) ≤
        C * T^(n^2+3-2*n) * log T := by
  obtain ⟨C,hC,hbound⟩ := splitDegreeCount_upper_uniform n b
  refine ⟨((Icc 3 (n/2)).card : ℝ) * C, by positivity, ?_⟩
  intro T hT
  have ht : 1 ≤ T := by linarith
  have hlog := log_nonneg ht
  rw [Nat.cast_sum, mul_assoc, mul_assoc, ← mul_assoc C, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro k hk
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  have hk' : k ∈ Icc 2 (n-2) := mem_Icc.mpr ⟨by omega, by omega⟩
  refine (hbound hT k hk').trans ?_
  have hprod := split_product_gt (k := k) (l := n-k) (n := n) hl (by omega) (by omega)
  have he : n^2-k*(n-k) ≤ n^2+3-2*n := by omega
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht he) hC) hlog

/-- §4, before the Galois sieve. The upper comparison uses an arbitrary
coprime quadratic split, while the lower comparison requires irreducibility. -/
theorem quadratic_remainder_bound {n : ℕ} (hn : 4 ≤ n) (b : Body) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 2 ≤ T →
      patternCount n ![2,n-2] b T true ≤ reducibleCount n b T - eigenvalueCount n b T ∧
      (↑(reducibleCount n b T - eigenvalueCount n b T) : ℝ) ≤
        (patternCount n ![2,n-2] b T false : ℝ) + C * T^(n^2+3-2*n) * log T := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨A,hA,hlarge⟩ := large_splits_upper hn b
  obtain ⟨B,hB,hprim⟩ := primary_error_upper n b
  refine ⟨A+B, add_nonneg hA hB, ?_⟩
  intro T hT
  refine ⟨quadratic_lower hn b T, ?_⟩
  have H := Nat.cast_le (α := ℝ) |>.mpr (quadratic_upper n (by omega) b T)
  rw [Nat.cast_add, Nat.cast_add, add_assoc] at H
  refine H.trans ?_
  rw [add_mul, add_mul]
  exact add_le_add le_rfl (add_le_add (hlarge hT) (hprim hT))

/-- The upper estimate in Theorem 1 for the remainder after removing the
integer eigenvalues, with a fixed constant for all T ≥ 2. -/
theorem reducible_without_eigenvalue_upper {n : ℕ} (hn : 4 ≤ n) (b : Body) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T →
      (↑(reducibleCount n b T - eigenvalueCount n b T) : ℝ) ≤
        C * T^(n^2+4-2*n) * log T := by
  obtain ⟨A,hA,hquad⟩ := splitDegreeCount_upper_pos (n := n) (k := 2) (l := n-2)
    (by omega) (by omega) (by omega) b
  obtain ⟨B,hB,hrest⟩ := quadratic_remainder_bound hn b
  refine ⟨A+B, add_pos_of_pos_of_nonneg hA hB, ?_⟩
  intro T hT
  have ht : 1 ≤ T := by linarith
  refine (hrest hT).2.trans ?_
  rw [patternCount_two, add_mul, add_mul, show n^2+4-2*n = n^2-2*(n-2) by omega]
  exact add_le_add (hquad hT) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) hB) (log_nonneg ht))

theorem reducible_without_eigenvalue_isBigO {n : ℕ} (hn : 4 ≤ n) (b : Body) :
    (fun T => (reducibleCount n b T : ℝ) - (eigenvalueCount n b T : ℝ)) =O[atTop]
      (fun T : ℝ => T^(n^2+4-2*n) * log T) := by
  obtain ⟨C,hC,h⟩ := reducible_without_eigenvalue_upper hn b
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
  have ht : 1 ≤ T := by linarith
  have hz := zero_le_one.trans ht
  have hl := log_nonneg ht
  rw [← Nat.cast_sub (eigenvalueCount_le_reducibleCount (by omega) b T),
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← mul_assoc]
  exact h hT

end Matrices
