module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
noncomputable section

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

def isometricEvolution (V : E →ₗᵢ[𝕜] E) (initial : E) : ℕ → E
  | 0 => initial
  | t+1 => V (isometricEvolution V initial t)

/-- Accumulate local consistency errors under the actual isometry. The
comparison packet need not have unit norm, and actual error vectors need not
remain in its radial support. -/
theorem isometricEvolution_error (V : E →ₗᵢ[𝕜] E) (initial : E)
    (packet : ℕ → E) (T : ℕ) :
    ‖isometricEvolution V initial T-packet T‖ ≤
      ‖initial-packet 0‖ +
        ∑ t ∈ Finset.range T, ‖V (packet t)-packet (t+1)‖ := by
  induction T with
  | zero => simp [isometricEvolution]
  | succ T ih =>
    rw [isometricEvolution,Finset.sum_range_succ]
    have he : V (isometricEvolution V initial T)-packet (T+1)=
        V (isometricEvolution V initial T-packet T)+
          (V (packet T)-packet (T+1)) := by
      rw [map_sub]
      abel
    rw [he]
    calc
      _ ≤ ‖V (isometricEvolution V initial T-packet T)‖+
          ‖V (packet T)-packet (T+1)‖ := norm_add_le _ _
      _ = ‖isometricEvolution V initial T-packet T‖+
          ‖V (packet T)-packet (T+1)‖ := by rw [V.norm_map]
      _ ≤ _ := by linarith

theorem isometricEvolution_error_le (V : E →ₗᵢ[𝕜] E) (initial : E)
    (packet : ℕ → E) (T : ℕ) (e0 : ℝ) (errors : ℕ → ℝ)
    (h0 : ‖initial-packet 0‖≤e0)
    (hlocal : ∀ t<T, ‖V (packet t)-packet (t+1)‖≤errors t) :
    ‖isometricEvolution V initial T-packet T‖≤e0+∑ t∈Finset.range T, errors t := by
  refine (isometricEvolution_error V initial packet T).trans ?_
  apply add_le_add h0
  exact Finset.sum_le_sum (fun t ht => hlocal t (Finset.mem_range.mp ht))

#print axioms isometricEvolution_error
#print axioms isometricEvolution_error_le
end
end AiMath.Quantum.Hamming
