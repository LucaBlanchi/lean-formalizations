module

public import AiMath.QuantumTailParityThresholdCore
public import AiMath.QuantumQueryParityMSS
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace AiMath.Quantum
open Filter Topology

theorem quantumThreshold_fixed_lower {ε₀ : ℝ} (hε₀pos : 0<ε₀) (hε₀ : ε₀<1/10) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop,
      (n:ℝ)/2+c*Real.sqrt (n:ℝ)≤(quantumThreshold n ε₀:ℝ) := by
  apply quantumThreshold_fixed_lower_of_parity _ hε₀pos hε₀
  intro n q hn hq hη
  exact worstQuantumError_parity_lower n q hn hq hη

/-- Main1, uniformly for every error below a fixed ε₀<1/10. -/
theorem quantumThreshold_uniform {ε₀ : ℝ} (hε₀pos : 0<ε₀) (hε₀ : ε₀<1/10) :
    ∃ a : ℝ, 0<a ∧ ∀ᶠ n : ℕ in atTop, ∀ ε : ℝ, 0<ε → ε≤ε₀ →
      (n:ℝ)/2+a*min (n:ℝ) (Real.sqrt ((n:ℝ)*Real.log (1/ε)))≤
          (quantumThreshold n ε:ℝ) ∧
      (quantumThreshold n ε:ℝ)≤
        (n:ℝ)/2+2*min (n:ℝ) (Real.sqrt ((n:ℝ)*Real.log (1/ε))) := by
  obtain ⟨c,hc,hfixed⟩ := quantumThreshold_fixed_lower hε₀pos hε₀
  apply quantumThreshold_uniform_epsilon_of_fixed_lower hc _ hfixed
  rw [Real.exp_neg]
  rw [←one_div]
  apply (le_div_iff₀ (Real.exp_pos 1)).mpr
  have hp := mul_lt_mul_of_pos_right hε₀ (Real.exp_pos 1)
  have he := Real.exp_one_lt_three
  linarith

#print axioms quantumThreshold_fixed_lower
#print axioms quantumThreshold_uniform
end AiMath.Quantum
