module

public import AiMath.QuantumMatrixChernoffMoments
public import AiMath.QuantumProbabilityMarkov
public import AiMath.QuantumRandomSOSFrameSpectral

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators MatrixOrder
open Matrix OdlyzkoPoonen
variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Coarse matrix Rademacher tail with an explicit finite moment order. -/
theorem signMatrixSum_quadratic_probability_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ι → Matrix κ κ ℝ) (hA : ∀ i, (A i).IsHermitian) (γ : ℝ) (hγ : 0≤γ)
    (hvar : (γ • (1:Matrix κ κ ℝ)-(∑ i, (A i)^2)).PosSemidef) (p : ℕ) :
    uniformProbability (fun w : ι → Bool => ∃ y : κ → ℝ,
      (1/2:ℝ)*(y ⬝ᵥ y) < y ⬝ᵥ (signMatrixSum A w *ᵥ y)) ≤
      (Fintype.card κ:ℝ)*(8*p*γ)^p := by
  have hs : ∀ w : ι → Bool, 0≤trace ((signMatrixSum A w)^(2*p)) := by
    intro w
    rw [hermitian_trace_even_power _ (signMatrixSum_hermitian A hA _) p]
    exact Finset.sum_nonneg fun i _ => by rw [pow_mul]; positivity
  have hm := uniform_markov (fun w : ι → Bool => trace ((signMatrixSum A w)^(2*p)))
    hs (by positivity : 0 < (1/2:ℝ)^(2*p))
  apply (uniformProbability_mono (fun w hw =>
    quadratic_failure_trace_bound _ (signMatrixSum_hermitian A hA _) (1/2) (by norm_num) p hw)).trans
  apply hm.trans
  apply (div_le_div_of_nonneg_right (signMatrixSum_trace_moment_bound A hA γ hγ hvar p)
    (by positivity : 0≤(1/2:ℝ)^(2*p))).trans_eq
  rw [pow_mul,mul_div_assoc,← div_pow]
  congr 1
  congr 1
  field_simp
  ring

#print axioms signMatrixSum_quadratic_probability_le
end AiMath.Quantum
