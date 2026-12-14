module

public import AiMath.QuantumQueryTheorem2Probability

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Filter Topology
open OdlyzkoPoonen

/-- The worst total Boolean function has parallel error asymptotic to γ/2.
The lower bound uses existence of a good truth table, not a minimizing or
maximizing quantum algorithm. -/
theorem worstParallelError_ratio_tendsto (q : ℕ → ℕ)
    (hqn : ∀ᶠ n in atTop,q n<n)
    (hγ : Tendsto (fun n => missingFraction n (q n)) atTop (𝓝 0)) :
    Tendsto (fun n => worstParallelError n (q n)/(missingFraction n (q n)/2)) atTop (𝓝 1) := by
  have hg0 : ∀ᶠ n in atTop,0<missingFraction n (q n) := by
    filter_upwards [hqn] with n hn
    rw [missingFraction_eq_binomialTail]
    exact binomialTail_pos hn
  have hgprob : ∀ᶠ n in atTop,uniformProbability (badParallelAverageError n (q n))<1 :=
    (badParallelAverageError_probability_tendsto q hqn hγ).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  have hl : Tendsto (fun n => 1-canonicalRelativeDefect n (missingFraction n (q n))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (canonicalRelativeDefect_tendsto (fun n => missingFraction n (q n)) hγ)
  have hu : Tendsto (fun n => 1/(1-missingFraction n (q n))) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1:ℝ))).div
      ((tendsto_const_nhds (x := (1:ℝ))).sub hγ) (by norm_num : (1:ℝ)-0≠0)
    change Tendsto (fun n => (1:ℝ)/(1-missingFraction n (q n))) atTop (𝓝 ((1:ℝ)/(1-0))) at hh
    simpa only [sub_zero,div_one] using hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [hg0,hgprob] with n hn hp
    exact worstParallelError_ratio_lower n (q n) hn hp
  · filter_upwards [hg0] with n hn
    exact worstParallelError_ratio_upper n (q n) hn

/-- The complete finite upper bound in Theorem 2, using its binomial-tail
notation directly. -/
theorem theorem2_parallel_upper (n q : ℕ) :
    worstParallelError n q≤min (1/2:ℝ) (binomialTail n q/(2*(1-binomialTail n q))) := by
  have hh := worstParallelError_upper n q
  rw [retainedFraction_one_sub_missing] at hh
  simpa only [sub_sub_cancel,missingFraction_eq_binomialTail] using hh

/-- The deterministic worst-function asymptotic in literal binomial notation. -/
theorem theorem2_worst_parallel_asymptotic (q : ℕ → ℕ)
    (hqn : ∀ᶠ n in atTop,q n<n)
    (hγ : Tendsto (fun n => binomialTail n (q n)) atTop (𝓝 0)) :
    Tendsto (fun n => worstParallelError n (q n)/(binomialTail n (q n)/2)) atTop (𝓝 1) := by
  simpa only [missingFraction_eq_binomialTail] using
    worstParallelError_ratio_tendsto q hqn (by simpa only [missingFraction_eq_binomialTail] using hγ)

/-- The almost-every-function asymptotic, simultaneously for physical
uniform-input and worst-input optimal errors, in binomial-tail notation. -/
theorem theorem2_almost_all_parallel_asymptotic (q : ℕ → ℕ)
    (hqn : ∀ᶠ n in atTop,q n<n)
    (hγ : Tendsto (fun n => binomialTail n (q n)) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0<δ) :
    Tendsto (fun n => uniformProbability (fun w : Cube n → Bool =>
      δ < |parallelAverageError n (q n) w/(binomialTail n (q n)/2)-1| ∨
        δ < |parallelError n (q n) w/(binomialTail n (q n)/2)-1|)) atTop (𝓝 0) := by
  simpa only [missingFraction_eq_binomialTail] using
    parallel_relative_error_probability_tendsto q hqn
      (by simpa only [missingFraction_eq_binomialTail] using hγ) δ hδ

#print axioms theorem2_parallel_upper
#print axioms theorem2_worst_parallel_asymptotic
#print axioms theorem2_almost_all_parallel_asymptotic
end AiMath.Quantum
