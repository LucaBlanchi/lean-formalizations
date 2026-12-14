module

public import AiMath.QuantumTailParallelRates
public import AiMath.QuantumQueryBatchMonotonicity

@[expose] public section

namespace AiMath.Quantum
open Filter Topology

theorem binomialTail_full (n : ℕ) : binomialTail n n=0 := by
  have he (w : Fin n → Bool) : ¬ n<OdlyzkoPoonen.trueBitCount w := by
    have hc : OdlyzkoPoonen.trueBitCount w≤n := by
      unfold OdlyzkoPoonen.trueBitCount
      exact (Finset.card_filter_le _ _).trans (by simp)
    omega
  simp [binomialTail,OdlyzkoPoonen.uniformProbability,he]

theorem worstParallelError_full_le (n : ℕ) : worstParallelError n n≤0 := by
  have h := theorem2_parallel_upper n n
  simpa [binomialTail_full] using h

/-- The actual physical simultaneous-query threshold has the coefficient
1/√2 in the moderate-deviation row of §4. -/
theorem parallelThreshold_moderate_limit (L : ℕ → ℝ)
    (hL : Tendsto L atTop atTop)
    (hL0 : Tendsto (fun n : ℕ => L n/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (normalizedProfileThreshold worstParallelError L) atTop (𝓝 ((Real.sqrt 2)⁻¹)) := by
  have hd : moderatePowerSlope 1=(Real.sqrt 2)⁻¹ := by norm_num [moderatePowerSlope]
  rw [←hd]
  apply normalizedProfileThreshold_tendsto_of_brackets worstParallelError L (moderatePowerSlope_pos (by decide)) hL
  · intro t ht htd
    have he : ∀ᶠ n in atTop, (1/4:ℝ)*(binomialTail n (moderateBudget t L n))^1≤
        worstParallelError n (moderateBudget t L n) := by
      filter_upwards [parallelError_moderate_envelopes ht L hL hL0] with n hn
      simpa only [pow_one] using hn.1
    exact errorProfileThreshold_moderate_lower worstParallelError L ht (by norm_num : (0:ℝ)<1/4) 1
      hL hL0 worstParallelError_antitone worstParallelError_full_le he
      (below_moderatePowerSlope (by decide : 0<1) ht htd)
  · intro t htd
    have ht := (moderatePowerSlope_pos (by decide : 0<1)).trans htd
    have he : ∀ᶠ n in atTop, worstParallelError n (moderateBudget t L n)≤
        (1:ℝ)*(binomialTail n (moderateBudget t L n))^1 := by
      filter_upwards [parallelError_moderate_envelopes ht L hL hL0] with n hn
      simpa only [pow_one,one_mul] using hn.2
    exact errorProfileThreshold_moderate_upper worstParallelError L ht (by norm_num : (0:ℝ)<1) 1
      hL hL0 he (above_moderatePowerSlope (by decide : 0<1) htd)

#print axioms parallelThreshold_moderate_limit
end AiMath.Quantum
