module

public import AiMath.LittlewoodColoredBinomialEntropy

@[expose] public section

namespace AiMath.Littlewood
open scoped BigOperators Classical

theorem binomial_generating_sum (N : ℕ) (t : ℝ) :
    (∑ k∈Finset.range (N+1),(N.choose k:ℝ)*t^k)=(1+t)^N := by
  rw [show 1+t=t+1 from add_comm _ _,add_pow]
  apply Finset.sum_congr rfl
  intro k _
  simp only [one_pow,mul_one]
  ring

/-- A single binomial term, with a positive generating-function weight. -/
theorem binomial_weight_le_exp (N k : ℕ) (t : ℝ) (ht : 0<t) :
    (N.choose k:ℝ)*t^k≤Real.exp ((N:ℝ)*t) := by
  by_cases hk : k≤N
  · calc
      _ ≤ ∑ j∈Finset.range (N+1),(N.choose j:ℝ)*t^j :=
        Finset.single_le_sum (fun j _ => by positivity) (Finset.mem_range.mpr (by omega))
      _ = (1+t)^N := binomial_generating_sum N t
      _ ≤ (Real.exp t)^N := pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp t]) N
      _ = _ := (Real.exp_nat_mul t N).symm
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero,zero_mul]
    exact (Real.exp_pos _).le

#print axioms binomial_weight_le_exp
end AiMath.Littlewood
