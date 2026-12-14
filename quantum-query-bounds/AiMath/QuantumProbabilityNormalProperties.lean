module

public import AiMath.QuantumProbabilityNormalCDF

@[expose] public section

namespace AiMath.Quantum
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical

theorem standardNormalCDF_monotone : Monotone standardNormalCDF := by
  intro x y hxy
  exact measureReal_mono (Iic_subset_Iic.mpr hxy)

/-- The value at zero is proved from Gaussian reflection invariance and
absence of an atom, not assumed as part of the CDF definition. -/
theorem standardNormalCDF_zero : standardNormalCDF 0=1/2 := by
  let μ : Measure ℝ := gaussianReal 0 1
  letI : NullSingletonClass μ := nullSingletonClass_gaussianReal (by norm_num)
  have hsym : μ.map (fun x : ℝ => -x)=μ := by
    simpa [μ] using (gaussianReal_map_neg (μ:=(0:ℝ)) (v:=(1:NNReal)))
  have hrefl : μ.real (Iic (0:ℝ))=μ.real (Ici (0:ℝ)) := by
    calc
      _ = (μ.map (fun x : ℝ => -x)).real (Iic (0:ℝ)) := by rw [hsym]
      _ = μ.real ((fun x : ℝ => -x) ⁻¹' Iic (0:ℝ)) := by
        rw [measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iic]
        rfl
      _ = _ := by
        congr 1
        ext x
        simp
  have hAE : Ici (0:ℝ) =ᵐ[μ] Ioi (0:ℝ) := by
    have hzero : ∀ᵐ x ∂μ, x≠(0:ℝ) := by
      rw [ae_iff]
      simp
    filter_upwards [hzero] with x hx
    apply propext
    constructor
    · intro h
      exact lt_of_le_of_ne h (Ne.symm hx)
    · intro h
      change (0:ℝ)≤x
      exact le_of_lt (show (0:ℝ)<x from h)
  have hnoatom := measureReal_congr hAE
  have hcompl : μ.real (Ioi (0:ℝ))=1-μ.real (Iic (0:ℝ)) := by
    have h := measureReal_compl (μ:=μ) (s:=Iic (0:ℝ)) measurableSet_Iic
    simpa only [compl_Iic, probReal_univ] using h
  change μ.real (Iic (0:ℝ))=1/2
  linarith

theorem normal_parity_parameter_nonneg {c : ℝ} (hc : 0≤c) :
    0≤2*standardNormalCDF (2*c)-1 := by
  have h := standardNormalCDF_monotone (show (0:ℝ)≤2*c by linarith)
  rw [standardNormalCDF_zero] at h
  linarith

theorem normal_parity_parameter_tendsto_zero :
    Tendsto (fun c : ℝ => 2*standardNormalCDF (2*c)-1) (𝓝 0) (𝓝 0) := by
  have hin : Tendsto (fun c : ℝ => 2*c) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto (fun c : ℝ => c) (𝓝 0) (𝓝 0)).const_mul (2:ℝ)
  have hphi : Tendsto standardNormalCDF (𝓝 (0:ℝ)) (𝓝 (standardNormalCDF 0)) :=
    standardNormalCDF_continuous.continuousAt.tendsto
  have h := hphi.comp hin
  have hh := (h.const_mul 2).sub_const 1
  simpa [standardNormalCDF_zero] using hh

#print axioms standardNormalCDF_zero
end AiMath.Quantum
