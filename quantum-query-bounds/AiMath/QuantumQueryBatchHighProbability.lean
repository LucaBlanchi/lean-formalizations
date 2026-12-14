module

public import AiMath.QuantumQueryBatchAverage
public import AiMath.QuantumCanonicalHighProbability

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Filter Topology
open OdlyzkoPoonen

/-- The good random parameters force a lower bound for the optimal uniform
error over all literal simultaneous bit-query algorithms. -/
theorem parallelAverageError_lower_of_good {n : ℕ} (q : ℕ) (w : Cube n → Bool)
    (hγ0 : 0<missingFraction n q) (hγ : missingFraction n q≤1/2)
    (hρ : correlationThreshold n≤1/2)
    (hgood : ¬badQuantumParameters n (missingFraction n q) w) :
    (missingFraction n q/2)*(1-canonicalRelativeDefect n (missingFraction n q)) ≤
      parallelAverageError n q w := by
  apply parallelAverageError_lower_of_canonical
  intro u E hu0 hu hE hEc
  exact canonical_error_lower_of_good q w hγ0 hγ hρ hgood E hE hEc u hu0 hu

/-- Bad uniform error for the actual physical simultaneous-query optimum. -/
def badParallelAverageError (n q : ℕ) (w : Cube n → Bool) : Prop :=
  parallelAverageError n q w <
    (missingFraction n q/2)*(1-canonicalRelativeDefect n (missingFraction n q))

/-- A low infimum would force a low canonical algorithm. The proof uses the
universal lower-bound transfer, never an assumed minimizing algorithm. -/
theorem badParallelAverageError_subset_canonical (n q : ℕ) (w : Cube n → Bool)
    (hbad : badParallelAverageError n q w) : badCanonicalError n q w := by
  by_contra hc
  have hl : (missingFraction n q/2)*(1-canonicalRelativeDefect n (missingFraction n q)) ≤
      parallelAverageError n q w := by
    apply parallelAverageError_lower_of_canonical
    intro u E hu0 hu hE hEc
    apply le_of_not_gt
    intro hlt
    exact hc ⟨E,u,hE,hEc,hu0,hu,hlt⟩
  exact (not_lt_of_ge hl) hbad

 theorem badParallelAverageError_probability_le_canonical (n q : ℕ) :
    uniformProbability (badParallelAverageError n q) ≤ uniformProbability (badCanonicalError n q) :=
  uniformProbability_mono (badParallelAverageError_subset_canonical n q)

 theorem badParallelAverageError_probability_bound (n q : ℕ)
    (hγ0 : 0<missingFraction n q) (hγ : missingFraction n q≤1/2)
    (hρ : correlationThreshold n≤1/2) :
    uniformProbability (badParallelAverageError n q) ≤
      2/(Fintype.card (Cube n):ℝ)+3*Real.sqrt (missingFraction n q) :=
  (badParallelAverageError_probability_le_canonical n q).trans
    (badCanonicalError_probability_bound n q hγ0 hγ hρ)

/-- Almost all Boolean functions attain the physical parallel uniform-error
lower bound along every actual nonempty tail tending to zero. -/
theorem badParallelAverageError_probability_tendsto (q : ℕ → ℕ)
    (hqn : ∀ᶠ n in atTop,q n<n)
    (hγ : Tendsto (fun n => missingFraction n (q n)) atTop (𝓝 0)) :
    Tendsto (fun n => uniformProbability (badParallelAverageError n (q n))) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => uniformProbability_nonneg _) (fun n =>
    badParallelAverageError_probability_le_canonical n (q n))
  exact badCanonicalError_probability_tendsto q hqn hγ

#print axioms badParallelAverageError_probability_tendsto
end AiMath.Quantum
