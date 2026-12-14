module

public import AiMath.QuantumAddressedAsymptotic
public import AiMath.QuantumAddressedNoiseCriterion

@[expose] public section

namespace AiMath.Quantum
open Filter Topology

/-- The selected inclusion probability converts the small-set density power
into a fixed inverse power of the logarithmic tail parameter. -/
theorem addressed_density_power {γ L : ℝ} (hγ : 0 < γ) (hL : 0 < L)
    (he : L = -Real.log γ) : γ^(addressedInclusion L)=L^(-100:ℝ) := by
  rw [Real.rpow_def_of_pos hγ,Real.rpow_def_of_pos hL]
  congr 1
  have hl : Real.log γ = -L := by linarith
  rw [hl]
  dsimp [addressedInclusion]
  field_simp <;> ring

 theorem addressed_density_ratio_tendsto (q : ℕ → ℕ)
    (hq : ∀ᶠ n in atTop,q n<n)
    (hg : Tendsto (fun n => missingFraction n (q n)) atTop (𝓝 0)) :
    Tendsto (fun n => missingFraction n (q n)^(addressedInclusion (addressedLogTail n (q n)))/
      addressedInclusion (addressedLogTail n (q n))) atTop (𝓝 0) := by
  let L := fun n => addressedLogTail n (q n)
  have hL := addressed_logTail_tendsto q hq hg
  have hn := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<99)).comp hL
  have hh := (hn.div_atTop (Real.tendsto_log_atTop.comp hL)).const_mul (1/100:ℝ)
  have hh' : Tendsto (fun n => (1/100:ℝ)*((L n)^(-99:ℝ)/Real.log (L n))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using hh
  apply hh'.congr'
  filter_upwards [hq,hL.eventually (eventually_gt_atTop 0),
    (Real.tendsto_log_atTop.comp hL).eventually (eventually_gt_atTop 0)] with n hn hln hlog
  have hp : 0 < missingFraction n (q n) := by
    rw [missingFraction_eq_binomialTail]
    exact binomialTail_pos hn
  rw [addressed_density_power hp hln rfl]
  dsimp only [addressedInclusion]
  rw [div_div_eq_mul_div,← Real.rpow_add_one hln.ne']
  norm_num
  ring

/-- The chosen multiplier approximation error is negligible compared with
its possibly vanishing spectral gap. -/
theorem addressed_sampling_ratio_tendsto (q : ℕ → ℕ)
    (hq : ∀ᶠ n in atTop,q n<n)
    (hg : Tendsto (fun n => missingFraction n (q n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (1/(n:ℝ)^3)^2/
      addressedInclusion (addressedLogTail n (q n))) atTop (𝓝 0) := by
  let L := fun n => addressedLogTail n (q n)
  have hL := addressed_logTail_tendsto q hq hg
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hup : Tendsto (fun n : ℕ => 1/(n:ℝ)^5) atTop (𝓝 0) := by
    have hh := ((tendsto_pow_atTop (by norm_num : (5:ℕ)≠0)).comp hnat).inv_tendsto_atTop
    change Tendsto (fun n : ℕ => ((n:ℝ)^5)⁻¹) atTop (𝓝 0) at hh
    simpa only [one_div] using hh
  apply squeeze_zero' ?_ ?_ hup
  · filter_upwards [hL.eventually (eventually_gt_atTop 0),
      (Real.tendsto_log_atTop.comp hL).eventually (eventually_ge_atTop 1)] with n hln hl
    dsimp only [addressedInclusion]
    positivity
  · filter_upwards [hq,eventually_gt_atTop 0,hL.eventually (eventually_gt_atTop 0),
      (Real.tendsto_log_atTop.comp hL).eventually (eventually_ge_atTop 1)] with n hn hn0 hln hl
    change 1 ≤ Real.log (L n) at hl
    have hnR : (0:ℝ)<n := by exact_mod_cast hn0
    have hlog2 : Real.log 2 ≤ 1 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      linarith
    have hLn : L n ≤ n := (addressed_logTail_upper n (q n) hn).trans
      (by nlinarith : (n:ℝ)*Real.log 2 ≤ n)
    have hp : 1/(n:ℝ) ≤ addressedInclusion (L n) := by
      dsimp only [addressedInclusion]
      apply (le_div_iff₀ hln).mpr
      have hh : L n/(n:ℝ) ≤ 1 := (div_le_one hnR).mpr hLn
      rw [one_div,mul_comm]
      change L n/(n:ℝ) ≤ 100*Real.log (L n)
      linarith
    calc
      _ ≤ (1/(n:ℝ)^3)^2/(1/(n:ℝ)) := div_le_div_of_nonneg_left (sq_nonneg _)
        (by positivity) hp
      _ = 1/(n:ℝ)^5 := by field_simp <;> ring

/-- Both independent contributions to the spectral criterion vanish for
all budgets in the small-tail regime. -/
theorem addressed_noise_ratio_tendsto (q : ℕ → ℕ)
    (hq : ∀ᶠ n in atTop,q n<n)
    (hg : Tendsto (fun n => missingFraction n (q n)) atTop (𝓝 0)) :
    Tendsto (fun n => (missingFraction n (q n)^(addressedInclusion (addressedLogTail n (q n)))+
      (1/(n:ℝ)^3)^2)/addressedInclusion (addressedLogTail n (q n))) atTop (𝓝 0) := by
  simpa only [add_div,add_zero] using
    (addressed_density_ratio_tendsto q hq hg).add (addressed_sampling_ratio_tendsto q hq hg)

#print axioms addressed_noise_ratio_tendsto
end AiMath.Quantum
