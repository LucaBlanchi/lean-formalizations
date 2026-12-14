module

public import AiMath.QuantumTailLinearNormalization
public import AiMath.QuantumTailUnrestricted
public import AiMath.QuantumTailThresholdNormalization

@[expose] public section

namespace AiMath.Quantum
open Filter Topology

/-- The unrestricted linear row is an interval of subsequential limits,
with the inverse rate clamped at 1 on both endpoints. -/
theorem quantumThreshold_linear_subseq_bounds (L : ℕ → ℝ) {a ℓ : ℝ} (ha : 0<a)
    (hL : Tendsto (fun n : ℕ => L n/(n:ℝ)) atTop (𝓝 a))
    (u : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    (hlim : Tendsto (fun k : ℕ => linearProfileThreshold worstQuantumError L (u k)) atTop (𝓝 ℓ)) :
    binomialRateInverse (a/2)≤ℓ ∧ ℓ≤binomialRateInverse a := by
  have ha2 : 0<a/2 := by positivity
  have hfull : ∀ n,worstQuantumError n n≤0 := fun n=>(worstQuantumError_full n).le
  have hℓ1 : ℓ≤1 := by
    apply le_of_tendsto hlim
    filter_upwards [hu.eventually (eventually_ge_atTop (1:ℕ))] with k hk
    exact linearProfileThreshold_le_one worstQuantumError L hfull (by omega)
  constructor
  · by_contra hbad
    have hl : ℓ<binomialRateInverse (a/2) := lt_of_not_ge hbad
    obtain ⟨s,hls,hsr⟩ := exists_between
      (max_lt hl (binomialRateInverse_half_lt ha2))
    have hs : 1/2<s := lt_of_le_of_lt (le_max_right _ _) hls
    have hls' : ℓ<s := lt_of_le_of_lt (le_max_left _ _) hls
    have hs1 : s<1 := hsr.trans_le (binomialRateInverse_bounds ha2.le).2
    have hI := (binomialRate_lt_iff_inverse ha2 hs hs1).mpr hsr
    have hbr := quantumThreshold_linear_lower L hs hs1 hL (by linarith : 2*binomialRate s<a)
    have hevent : ∀ᶠ k : ℕ in atTop,
        (⌊s*(u k:ℝ)⌋₊:ℝ)/(u k:ℝ)≤linearProfileThreshold worstQuantumError L (u k) := by
      filter_upwards [hu.eventually hbr] with k hk
      exact linearProfileThreshold_budget_le worstQuantumError L hk.le
    have hlower := le_of_tendsto_of_tendsto
      ((linearBudget_fraction_tendsto (show 0≤s by linarith)).comp hu) hlim hevent
    linarith
  · by_contra hbad
    have hl : binomialRateInverse a<ℓ := lt_of_not_ge hbad
    obtain ⟨s,hrs,hsl⟩ := exists_between hl
    have hs : 1/2<s := (binomialRateInverse_half_lt ha).trans hrs
    have hs1 : s<1 := hsl.trans_le hℓ1
    have hI := (inverse_lt_iff_binomialRate ha hs hs1).mp hrs
    have hbr := quantumThreshold_linear_upper L hs hs1 hL hI
    have hevent : ∀ᶠ k : ℕ in atTop,
        linearProfileThreshold worstQuantumError L (u k)≤(⌊s*(u k:ℝ)⌋₊:ℝ)/(u k:ℝ) := by
      filter_upwards [hu.eventually hbr] with k hk
      exact linearProfileThreshold_le_budget worstQuantumError L hk
    have hupper := le_of_tendsto_of_tendsto hlim
      ((linearBudget_fraction_tendsto (show 0≤s by linarith)).comp hu) hevent
    linarith

/-- The unrestricted moderate row is likewise an interval of actual
subsequential threshold limits. -/
theorem quantumThreshold_moderate_subseq_bounds (L : ℕ → ℝ) {ℓ : ℝ}
    (hL : Tendsto L atTop atTop)
    (hL0 : Tendsto (fun n : ℕ => L n/(n:ℝ)) atTop (𝓝 0))
    (u : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    (hlim : Tendsto (fun k : ℕ => normalizedProfileThreshold worstQuantumError L (u k)) atTop (𝓝 ℓ)) :
    (1/2:ℝ)≤ℓ ∧ ℓ≤(Real.sqrt 2)⁻¹ := by
  constructor
  · by_contra hb
    have hl : ℓ<1/2 := lt_of_not_ge hb
    obtain ⟨t,hlt,hth⟩ := exists_between (max_lt hl (by norm_num : (0:ℝ)<1/2))
    have ht : 0<t := lt_of_le_of_lt (le_max_right _ _) hlt
    have hlt' : ℓ<t := lt_of_le_of_lt (le_max_left _ _) hlt
    have hsq := mul_self_lt_mul_self ht.le hth
    have hbr := quantumThreshold_moderate_lower L ht hL hL0 (by nlinarith : 4*t^2<1)
    have he := le_normalizedProfileThreshold_subseq worstQuantumError L ht.le hL hbr u hu hlim
    linarith
  · have hd : moderatePowerSlope 1=(Real.sqrt 2)⁻¹ := by norm_num [moderatePowerSlope]
    rw [←hd]
    by_contra hb
    obtain ⟨t,hdt,htl⟩ := exists_between (lt_of_not_ge hb)
    have ht := (moderatePowerSlope_pos (by decide : 0<1)).trans hdt
    have hsq := above_moderatePowerSlope (by decide : 0<1) hdt
    have hbr := quantumThreshold_moderate_upper L ht hL hL0 (by norm_num at hsq; exact hsq)
    have he := normalizedProfileThreshold_subseq_le worstQuantumError L ht.le hL hbr u hu hlim
    linarith

#print axioms quantumThreshold_moderate_subseq_bounds
#print axioms quantumThreshold_linear_subseq_bounds
end AiMath.Quantum
