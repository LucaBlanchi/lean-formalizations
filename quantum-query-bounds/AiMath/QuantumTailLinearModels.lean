module

public import AiMath.QuantumTailLinearNormalization
public import AiMath.QuantumTailSOS
public import AiMath.QuantumTailParallel

@[expose] public section

namespace AiMath.Quantum
open Filter Topology

theorem binomialTail_linear_budget_tendsto_zero {s : ℝ} (hs : 1/2<s) (hs1 : s<1) :
    Tendsto (fun n : ℕ => binomialTail n ⌊s*(n:ℝ)⌋₊) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp := binomialRate_strictMono (by norm_num : (1/2:ℝ)∈Set.Icc (1/2:ℝ) 1) ⟨hs.le,hs1.le⟩ hs
  rw [binomialRate_half] at hp
  have hprod := hN.atTop_mul_neg (neg_neg_of_pos hp) (binomialTail_linear_budget hs hs1)
  have hbot : Tendsto (fun n : ℕ => Real.log (binomialTail n ⌊s*(n:ℝ)⌋₊)) atTop atBot := by
    apply hprod.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact mul_div_cancel₀ _ (by exact_mod_cast (show n≠0 by omega) : (n:ℝ)≠0)
  apply (Real.tendsto_exp_atBot.comp hbot).congr'
  filter_upwards [linearBudget_eventually_lt (show 0≤s by linarith) hs1] with n hn
  exact Real.exp_log (binomialTail_pos hn)

theorem parallelError_linear_envelopes {s : ℝ} (hs : 1/2<s) (hs1 : s<1) :
    ∀ᶠ n : ℕ in atTop,
      (1/4:ℝ)*binomialTail n ⌊s*(n:ℝ)⌋₊≤worstParallelError n ⌊s*(n:ℝ)⌋₊ ∧
      worstParallelError n ⌊s*(n:ℝ)⌋₊≤binomialTail n ⌊s*(n:ℝ)⌋₊ := by
  have hqn := linearBudget_eventually_lt (show 0≤s by linarith) hs1
  have he := theorem2_worst_parallel_asymptotic (fun n => ⌊s*(n:ℝ)⌋₊) hqn
    (binomialTail_linear_budget_tendsto_zero hs hs1)
  have hlo := (tendsto_order.mp he).1 (1/2) (by norm_num)
  have hhi := (tendsto_order.mp he).2 2 (by norm_num)
  filter_upwards [hqn,hlo,hhi] with n hn hl hu
  have hd : 0<binomialTail n ⌊s*(n:ℝ)⌋₊/2 := div_pos (binomialTail_pos hn) (by norm_num)
  have hl' := (lt_div_iff₀ hd).mp hl
  have hu' := (div_lt_iff₀ hd).mp hu
  constructor <;> nlinarith

/-- The parallel linear-rate row, including saturation a≥log 2. -/
theorem parallelThreshold_linear_limit (L : ℕ → ℝ) {a : ℝ} (ha : 0<a)
    (hL : Tendsto (fun n : ℕ => L n/(n:ℝ)) atTop (𝓝 a)) :
    Tendsto (linearProfileThreshold worstParallelError L) atTop (𝓝 (binomialRateInverse a)) := by
  have h := linearPowerThreshold_tendsto worstParallelError L ha
    (by norm_num : (0:ℝ)<1/4) (by norm_num : (0:ℝ)<1) 1 (by decide) hL
    worstParallelError_antitone worstParallelError_full_le (by
      intro s hs hs1
      simpa only [pow_one,one_mul] using parallelError_linear_envelopes hs hs1)
  simpa only [Nat.cast_one,div_one] using h

/-- The SOS linear-rate row, including saturation a≥2 log 2. -/
theorem sosThreshold_linear_limit (L : ℕ → ℝ) {a : ℝ} (ha : 0<a)
    (hL : Tendsto (fun n : ℕ => L n/(n:ℝ)) atTop (𝓝 a)) :
    Tendsto (linearProfileThreshold sosErrorProfile L) atTop (𝓝 (binomialRateInverse (a/2))) := by
  exact linearPowerThreshold_tendsto sosErrorProfile L ha
    (by norm_num : (0:ℝ)<1/32) (by norm_num : (0:ℝ)<2) 2 (by decide) hL
    sosErrorProfile_antitone sosErrorProfile_full (fun s _ _=>Eventually.of_forall (fun n=>sosErrorProfile_bounds n _))

#print axioms parallelThreshold_linear_limit
#print axioms sosThreshold_linear_limit
end AiMath.Quantum
