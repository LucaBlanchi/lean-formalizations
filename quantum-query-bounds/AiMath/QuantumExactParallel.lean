module

public import AiMath.QuantumQueryTheorem2Probability
public import AiMath.QuantumQueryBatchMonotonicity
public import AiMath.QuantumQuerySingletonMissingCharacter

@[expose] public section

namespace AiMath.Quantum
open Filter Topology OdlyzkoPoonen

/-- Even vanishing infimal error at any strictly smaller budget is atypical. -/
theorem random_exact_parallel_requires_all :
    Tendsto (fun n => uniformProbability (fun f : Cube n → Bool =>
      ∃ q < n, parallelError n q f ≤ 0)) atTop (𝓝 0) := by
  let r : ℕ → ℕ := fun n => n-1
  have hr : ∀ᶠ n in atTop, r n < n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp [r]
    omega
  have hg : Tendsto (fun n => missingFraction n (r n)) atTop (𝓝 0) := by
    have hl := (tendsto_pow_atTop_atTop_of_one_lt (r := (2:ℝ)) (by norm_num)).inv_tendsto_atTop
    apply hl.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h := retainedFraction_one_sub_missing n (n-1)
    rw [retainedFraction_one_missing n hn] at h
    have he : ((2:ℝ)^n-1)/2^n = 1-((2:ℝ)^n)⁻¹ := by field_simp
    dsimp [r]
    linarith
  apply squeeze_zero' (Eventually.of_forall (fun n => uniformProbability_nonneg _)) ?_
    (parallel_relative_error_probability_tendsto r hr hg (1/2) (by norm_num))
  filter_upwards [hr] with n hn
  apply uniformProbability_mono
  rintro f ⟨q,hq,he⟩
  right
  have hle : parallelError n (r n) f ≤ 0 :=
    (parallelError_antitone n f (show q ≤ r n by dsimp [r]; omega)).trans he
  have hd := div_nonpos_of_nonpos_of_nonneg hle
    (div_nonneg (missingFraction_nonneg n (r n)) (by norm_num : (0:ℝ) ≤ 2))
  exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

theorem random_exact_parallel_feasible :
    Tendsto (fun n => uniformProbability (fun f : Cube n → Bool =>
      ∃ q < n, (0:ℝ) ∈ parallelFeasibleErrors false n q f)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun n => uniformProbability_nonneg _)) ?_
    random_exact_parallel_requires_all
  filter_upwards with n
  apply uniformProbability_mono
  rintro f ⟨q,hq,he⟩
  exact ⟨q,hq,csInf_le (parallelFeasibleErrors_bddBelow false n q f) he⟩

#print axioms random_exact_parallel_feasible
end AiMath.Quantum
