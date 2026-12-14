module

public import AiMath.QuantumProbabilityNormalProperties
public import AiMath.QuantumTailUniformAssembly

@[expose] public section

namespace AiMath.Quantum
open Filter Topology

noncomputable def parityScalarBound (θ : ℝ) : ℝ :=
  (1/Real.sqrt 2+Real.sqrt θ)^2
noncomputable def parityScalarError (θ : ℝ) : ℝ :=
  (1-parityScalarBound θ)/(4+2*parityScalarBound θ)

theorem parityScalarBound_continuous : Continuous parityScalarBound := by
  unfold parityScalarBound
  fun_prop

theorem parityScalarError_continuous : Continuous parityScalarError := by
  unfold parityScalarError
  apply Continuous.div
  · exact continuous_const.sub parityScalarBound_continuous
  · exact continuous_const.add (continuous_const.mul parityScalarBound_continuous)
  · intro θ
    have hb : 0≤parityScalarBound θ := sq_nonneg _
    linarith

theorem parityScalarBound_tendsto_zero :
    Tendsto parityScalarBound (𝓝 0) (𝓝 (1/2)) := by
  have hs : Tendsto (fun θ : ℝ => (1/Real.sqrt 2)+Real.sqrt θ) (𝓝 0)
      (𝓝 (1/Real.sqrt 2)) := by
    simpa using tendsto_const_nhds.add (Real.continuous_sqrt.continuousAt.tendsto (x:=0))
  have he : (1/Real.sqrt 2)^2=(1/2:ℝ) := by
    rw [div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  change Tendsto (fun θ : ℝ => (1/Real.sqrt 2+Real.sqrt θ)^2) (𝓝 0) (𝓝 (1/2))
  simpa only [he] using hs.pow 2

theorem parityScalarError_tendsto_zero :
    Tendsto parityScalarError (𝓝 0) (𝓝 (1/10)) := by
  have hs := parityScalarBound_tendsto_zero
  have hnum := (tendsto_const_nhds (x:=(1:ℝ))).sub hs
  have hden := (tendsto_const_nhds (x:=(4:ℝ))).add (hs.const_mul 2)
  have h := hnum.div hden (by norm_num : (4:ℝ)+2*(1/2)≠0)
  change Tendsto (fun θ : ℝ => (1-parityScalarBound θ)/(4+2*parityScalarBound θ)) (𝓝 0) (𝓝 (1/10))
  norm_num at h
  exact h

/-- A positive central-budget slope can make the MSS/parity lower error
arbitrarily close to 1/10. No quantum or frame theorem is assumed here. -/
theorem exists_small_parity_slope {ε₀ : ℝ} (hε₀ : ε₀<1/10) :
    ∃ c : ℝ, 0<c ∧
      parityScalarBound (2*standardNormalCDF (2*c)-1)<1 ∧
      ε₀<parityScalarError (2*standardNormalCDF (2*c)-1) := by
  have hb := parityScalarBound_tendsto_zero.comp normal_parity_parameter_tendsto_zero
  have he := parityScalarError_tendsto_zero.comp normal_parity_parameter_tendsto_zero
  have hb' : ∀ᶠ c : ℝ in 𝓝 0, parityScalarBound (2*standardNormalCDF (2*c)-1)<1 :=
    (tendsto_order.mp hb).2 1 (by norm_num)
  have he' : ∀ᶠ c : ℝ in 𝓝 0, ε₀<parityScalarError (2*standardNormalCDF (2*c)-1) :=
    (tendsto_order.mp he).1 ε₀ hε₀
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp (hb'.and he')
  refine ⟨δ/2,by positivity,?_⟩
  apply hh
  simp only [dist_zero_right,Real.norm_eq_abs,abs_of_pos (show (0:ℝ)<δ/2 by positivity)]
  linarith

#print axioms exists_small_parity_slope
end AiMath.Quantum
