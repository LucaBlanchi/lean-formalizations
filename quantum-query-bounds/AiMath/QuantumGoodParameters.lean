module

public import AiMath.QuantumRandomFourierParameters

@[expose] public section

namespace AiMath.Quantum
open Filter Topology

/-- The actual bad event already bounded on the full finite truth-table space. -/
def badQuantumParameters (n : ℕ) (γ : ℝ) (w : Cube n → Bool) : Prop :=
  (∃ z : Cube n, z ≠ (fun _ => false) ∧
    correlationThreshold n ≤ |finiteAutocorrelation (cubeTranslate z) w|) ∨
    (Real.sqrt γ)⁻¹ ≤ quantumKappa w

 theorem good_parameters_autocorrelation_upper {n : ℕ} (γ : ℝ) (w : Cube n → Bool)
    (hgood : ¬badQuantumParameters n γ w) :
    ∀ z : Cube n, z ≠ (fun _ => false) →
      realAutocorrelation (fun x => fairSign (w x)) z ≤ correlationThreshold n := by
  intro z hz
  rw [realAutocorrelation_signs_eq]
  apply (le_abs_self _).trans
  have hnot : ¬correlationThreshold n ≤ |finiteAutocorrelation (cubeTranslate z) w| := by
    intro h
    exact hgood (Or.inl ⟨z,hz,h⟩)
  exact (lt_of_not_ge hnot).le

 theorem good_parameters_gammaKappa_le_sqrt {n : ℕ} (γ : ℝ) (hγ : 0 < γ)
    (w : Cube n → Bool) (hgood : ¬badQuantumParameters n γ w) :
    γ*quantumKappa w ≤ Real.sqrt γ := by
  have hk : quantumKappa w < (Real.sqrt γ)⁻¹ := by
    apply lt_of_not_ge
    intro h
    exact hgood (Or.inr h)
  have hs : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  have he : γ*(Real.sqrt γ)⁻¹=Real.sqrt γ := by
    calc
      γ*(Real.sqrt γ)⁻¹=(Real.sqrt γ*Real.sqrt γ)*(Real.sqrt γ)⁻¹ := by
        rw [Real.mul_self_sqrt hγ.le]
      _ = Real.sqrt γ := by rw [mul_assoc,mul_inv_cancel₀ hs,mul_one]
  exact (mul_le_mul_of_nonneg_left hk.le hγ.le).trans_eq he

noncomputable def canonicalRelativeDefect (n : ℕ) (γ : ℝ) : ℝ :=
  Real.sqrt (γ+correlationThreshold n)+16*Real.sqrt (Real.sqrt γ)

 theorem canonicalRelativeDefect_tendsto (γ : ℕ → ℝ)
    (hγ : Tendsto γ atTop (𝓝 0)) :
    Tendsto (fun n => canonicalRelativeDefect n (γ n)) atTop (𝓝 0) := by
  have h1 := (hγ.add correlationThreshold_tendsto).sqrt
  have h2 := hγ.sqrt.sqrt.const_mul 16
  simpa [canonicalRelativeDefect] using h1.add h2

 theorem badQuantumParameters_probability_tendsto (γ : ℕ → ℝ)
    (hγ : ∀ n, 0 < γ n) (hlim : Tendsto γ atTop (𝓝 0)) :
    Tendsto (fun n => OdlyzkoPoonen.uniformProbability
      (badQuantumParameters n (γ n))) atTop (𝓝 0) :=
  quantum_good_parameters_failure_tendsto γ hγ hlim

#print axioms good_parameters_gammaKappa_le_sqrt
#print axioms canonicalRelativeDefect_tendsto
end AiMath.Quantum
