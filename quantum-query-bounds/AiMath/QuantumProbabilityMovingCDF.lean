module

public import AiMath.QuantumProbabilityNormalCDF

@[expose] public section

namespace AiMath.Quantum
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical

/-- The CDF convergence remains valid at every convergent moving cutoff. -/
theorem standardizedCount_moving_cdf_tendsto (u : ℕ → ℝ) {t : ℝ}
    (hu : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun n : ℕ => OdlyzkoPoonen.uniformProbability
      (fun w : Fin n → Bool => standardizedCount n w≤u n)) atTop (𝓝 (standardNormalCDF t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε3 : 0<ε/3 := by linarith
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp
    standardNormalCDF_continuous.continuousAt (ε/3) hε3
  let r := δ/2
  have hr : 0<r := by dsimp [r]; linarith
  have hFl : dist (standardNormalCDF (t-r)) (standardNormalCDF t)<ε/3 := by
    apply hd
    rw [Real.dist_eq, show (t-r)-t= -r by ring, abs_neg, abs_of_pos hr]
    dsimp [r]
    linarith
  have hFh : dist (standardNormalCDF (t+r)) (standardNormalCDF t)<ε/3 := by
    apply hd
    rw [Real.dist_eq, show (t+r)-t=r by ring, abs_of_pos hr]
    dsimp [r]
    linarith
  have hlow := Metric.tendsto_nhds.mp (standardizedCount_cdf_tendsto (t-r)) (ε/3) hε3
  have hhigh := Metric.tendsto_nhds.mp (standardizedCount_cdf_tendsto (t+r)) (ε/3) hε3
  have hcut := Metric.tendsto_nhds.mp hu r hr
  filter_upwards [hlow,hhigh,hcut] with n hnlo hnhi hnu
  have hpos : t-r≤u n ∧ u n≤t+r := by
    rw [Real.dist_eq] at hnu
    have hh := abs_lt.mp hnu
    constructor <;> linarith
  have hPl : OdlyzkoPoonen.uniformProbability (fun w : Fin n → Bool => standardizedCount n w≤t-r) ≤
      OdlyzkoPoonen.uniformProbability (fun w : Fin n → Bool => standardizedCount n w≤u n) := by
    apply OdlyzkoPoonen.uniformProbability_mono
    intro w hw
    exact hw.trans hpos.1
  have hPh : OdlyzkoPoonen.uniformProbability (fun w : Fin n → Bool => standardizedCount n w≤u n) ≤
      OdlyzkoPoonen.uniformProbability (fun w : Fin n → Bool => standardizedCount n w≤t+r) := by
    apply OdlyzkoPoonen.uniformProbability_mono
    intro w hw
    exact hw.trans hpos.2
  rw [Real.dist_eq] at hFl hFh hnlo hnhi ⊢
  have hlF := abs_lt.mp hFl
  have hhF := abs_lt.mp hFh
  have hlP := abs_lt.mp hnlo
  have hhP := abs_lt.mp hnhi
  apply abs_lt.mpr
  constructor <;> linarith

#print axioms standardizedCount_moving_cdf_tendsto
end AiMath.Quantum
