module

public import AiMath.QuantumTailThresholdNormalization
public import AiMath.QuantumQueryTheorem2Maximum

@[expose] public section

namespace AiMath.Quantum
open Filter Topology

theorem binomialTail_moderate_budget_tendsto_zero {t : ℝ} (ht : 0<t) (L : ℕ → ℝ)
    (hL : Tendsto L atTop atTop)
    (hL0 : Tendsto (fun n : ℕ => L n/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => binomialTail n (moderateBudget t L n)) atTop (𝓝 0) := by
  have hz := moderateBudget_normalized_tendsto ht.le L hL
  have hr := moderate_eventual_regularity (moderateBudget t L) L ht hL hL0 hz
  have hlog := binomialTail_moderate_budget ht L hL hL0
  have hprod := hL.atTop_mul_neg (show -2*t^2<0 by nlinarith [sq_pos_of_pos ht]) hlog
  have hbot : Tendsto (fun n => Real.log (binomialTail n (moderateBudget t L n))) atTop atBot := by
    apply hprod.congr'
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    exact mul_div_cancel₀ _ hn.ne'
  have he := Real.tendsto_exp_atBot.comp hbot
  apply he.congr'
  filter_upwards [hr] with n hn
  exact Real.exp_log (binomialTail_pos hn.2.2.2.1)

/-- Main2 supplies actual physical parallel-error envelopes at every moderate
budget. The constants are deliberately coarse; their logarithmic cost is zero. -/
theorem parallelError_moderate_envelopes {t : ℝ} (ht : 0<t) (L : ℕ → ℝ)
    (hL : Tendsto L atTop atTop)
    (hL0 : Tendsto (fun n : ℕ => L n/(n:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      (1/4:ℝ)*binomialTail n (moderateBudget t L n) ≤ worstParallelError n (moderateBudget t L n) ∧
      worstParallelError n (moderateBudget t L n) ≤ binomialTail n (moderateBudget t L n) := by
  have hz := moderateBudget_normalized_tendsto ht.le L hL
  have hr := moderate_eventual_regularity (moderateBudget t L) L ht hL hL0 hz
  have hqn : ∀ᶠ n in atTop, moderateBudget t L n<n := hr.mono (fun _ hn => hn.2.2.2.1)
  have he := theorem2_worst_parallel_asymptotic (moderateBudget t L) hqn
    (binomialTail_moderate_budget_tendsto_zero ht L hL hL0)
  have hlo := (tendsto_order.mp he).1 (1/2) (by norm_num)
  have hhi := (tendsto_order.mp he).2 2 (by norm_num)
  filter_upwards [hqn,hlo,hhi] with n hn hl hu
  have hg := binomialTail_pos hn
  have hd : 0<binomialTail n (moderateBudget t L n)/2 := by positivity
  have hl' := (lt_div_iff₀ hd).mp hl
  have hu' := (div_lt_iff₀ hd).mp hu
  constructor <;> nlinarith

#print axioms binomialTail_moderate_budget_tendsto_zero
#print axioms parallelError_moderate_envelopes
end AiMath.Quantum
