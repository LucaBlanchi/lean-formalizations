module

public import AiMath.QuantumProbabilityKappaVariance
public import AiMath.QuantumProbabilityHighProbability

@[expose] public section

namespace AiMath.Quantum
open OdlyzkoPoonen Filter Topology
open scoped Classical

/-- A fixed fourth-moment bound holds outside an explicit budget-independent
exceptional fraction, as asserted in the manuscript. -/
theorem quantumKappa_ge_four_probability (n : ℕ) :
    uniformProbability (fun w : Cube n → Bool => 4≤quantumKappa w)≤24/(2:ℝ)^n := by
  let N := (2:ℝ)^n
  let m := 3-2/N
  have hN : 0<N := by dsimp [N]; positivity
  have hN1 : 1≤N := by dsimp [N]; exact one_le_pow₀ (by norm_num)
  have hm : m≤3 := by dsimp [m]; linarith [div_nonneg (by norm_num : (0:ℝ)≤2) hN.le]
  have hmark := uniform_markov (fun w : Cube n → Bool => (quantumKappa w-m)^2)
    (fun _ => sq_nonneg _) (by norm_num : (0:ℝ)<1)
  rw [quantumKappa_variance, div_one] at hmark
  have hp : uniformProbability (fun w : Cube n → Bool => 4≤quantumKappa w)≤
      24*N*(N-1)*(N-2)/N^4 := by
    apply le_trans _ hmark
    apply uniformProbability_mono
    intro w hw
    have hx : 1≤quantumKappa w-m := by linarith
    nlinarith [sq_nonneg (quantumKappa w-m-1)]
  apply hp.trans
  apply (div_le_div_iff₀ (pow_pos hN 4) hN).mpr
  have hh := mul_nonneg (sq_nonneg N) (sub_nonneg.mpr hN1)
  nlinarith

theorem quantumKappa_ge_four_probability_tendsto :
    Tendsto (fun n : ℕ => uniformProbability (fun w : Cube n → Bool => 4≤quantumKappa w))
      atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hb : Tendsto (fun n : ℕ => 24/(2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  exact squeeze_zero (fun _ => uniformProbability_nonneg _) quantumKappa_ge_four_probability hb

/-- Both random-function estimates are simultaneous and independent of q. -/
theorem budget_independent_good_parameters_probability (n : ℕ) :
    uniformProbability (fun w : Cube n → Bool =>
      (∃ z : Cube n, z≠(fun _ => false) ∧
        correlationThreshold n≤|finiteAutocorrelation (cubeTranslate z) w|) ∨
      4≤quantumKappa w) ≤26/(Fintype.card (Cube n):ℝ) := by
  have h := (uniformProbability_or_le_add _ _).trans
    (add_le_add (cubeAutocorrelation_high_probability n) (quantumKappa_ge_four_probability n))
  have hcard : (Fintype.card (Cube n):ℝ)=(2:ℝ)^n := by simp [Cube]
  rw [hcard]
  rw [hcard] at h
  convert h using 1 <;> ring

#print axioms budget_independent_good_parameters_probability
end AiMath.Quantum
