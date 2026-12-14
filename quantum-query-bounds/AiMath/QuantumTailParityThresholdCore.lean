module

public import AiMath.QuantumTailParityScalar
public import AiMath.QuantumProbabilityCentralLimit
public import AiMath.QuantumProbabilityDimensions

@[expose] public section

namespace AiMath.Quantum
open Filter Topology

/-- The CLT is applied to the literal retained Fourier fraction in the frame. -/
theorem centralBudget_parity_parameter_limit {c : ℝ} (hc : 0≤c) :
    Tendsto (fun n => 2*retainedFraction n (centralBudget c n)-1) atTop
      (𝓝 (2*standardNormalCDF (2*c)-1)) := by
  have he (n : ℕ) : 2*retainedFraction n (centralBudget c n)-1=
      2*(1-binomialTail n (centralBudget c n))-1 := by
    have h := retainedFraction_complement n (centralBudget c n)
    rw [missingFraction_eq_binomialTail] at h
    linarith
  simp_rw [he]
  exact binomial_parity_parameter_limit hc

theorem centralBudget_ge_half_eventually {c : ℝ} (hc : 0<c) :
    ∀ᶠ n : ℕ in atTop, n/2≤centralBudget c n := by
  have hz := centralBudget_standard_cutoff_tendsto hc.le
  have hp := (tendsto_order.mp hz).1 0 (by linarith)
  filter_upwards [hp,eventually_ge_atTop (1:ℕ)] with n hn hn0
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hnR
  have hnum := (lt_div_iff₀ hs).mp hn
  have hreal : (n:ℝ)<2*(centralBudget c n:ℝ) := by linarith
  have hnat : n<2*centralBudget c n := by exact_mod_cast hreal
  omega

/-- The fixed-error lower threshold needed by the uniform assembly, obtained
from the proved parity frame partition and the finite-binomial CLT. -/
theorem quantumThreshold_fixed_lower_of_parity
    (hparity : ∀ n q : ℕ, 0<n → n/2≤q →
      parityScalarBound (2*retainedFraction n q-1)<1 →
      parityScalarError (2*retainedFraction n q-1)≤worstQuantumError n q)
    {ε₀ : ℝ} (hε₀pos : 0<ε₀) (hε₀ : ε₀<1/10) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop,
      (n:ℝ)/2+c*Real.sqrt (n:ℝ)≤(quantumThreshold n ε₀:ℝ) := by
  obtain ⟨c,hc,hbound,herror⟩ := exists_small_parity_slope hε₀
  let θ := 2*standardNormalCDF (2*c)-1
  have hθ := centralBudget_parity_parameter_limit hc.le
  have hb : Tendsto (fun n => parityScalarBound (2*retainedFraction n (centralBudget c n)-1)) atTop
      (𝓝 (parityScalarBound θ)) := by
    exact parityScalarBound_continuous.continuousAt.tendsto.comp hθ
  have he : Tendsto (fun n =>
      (1-parityScalarBound (2*retainedFraction n (centralBudget c n)-1))/(4+2*parityScalarBound (2*retainedFraction n (centralBudget c n)-1)))
      atTop (𝓝 (parityScalarError θ)) := by
    exact parityScalarError_continuous.continuousAt.tendsto.comp hθ
  have hb' := (tendsto_order.mp hb).2 1 hbound
  have he' := (tendsto_order.mp he).1 ε₀ herror
  refine ⟨c,hc,?_⟩
  filter_upwards [hb',he',centralBudget_ge_half_eventually hc,eventually_ge_atTop (1:ℕ)]
    with n hnη hnerr hnq hn0
  have hfinite := hparity n (centralBudget c n) (by omega) hnq hnη
  have hne : {q : ℕ | worstQuantumError n q≤ε₀}.Nonempty :=
    ⟨n,(worstQuantumError_full n).le.trans hε₀pos.le⟩
  have hqM := lt_errorProfileThreshold worstQuantumError n (centralBudget c n) ε₀ hne
    (worstQuantumError_antitone n) (hnerr.trans_le hfinite)
  have hcast : (centralBudget c n:ℝ)+1≤(quantumThreshold n ε₀:ℝ) := by exact_mod_cast hqM
  have hfloor := Nat.lt_floor_add_one ((n:ℝ)/2+c*Real.sqrt (n:ℝ))
  exact (le_of_lt hfloor).trans hcast

end AiMath.Quantum
