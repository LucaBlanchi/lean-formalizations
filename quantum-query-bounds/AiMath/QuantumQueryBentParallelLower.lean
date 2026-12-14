module

public import AiMath.QuantumQueryBentMeasurementBound
public import AiMath.QuantumQueryBatchAverage

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

/-- The bent lower bound applies to every actual simultaneous bit-query
algorithm, including complex states and arbitrary complete measurements. -/
theorem parallelError_bent_lower {n q : ℕ} (hq : q<n) (f : Cube n→Bool)
    (hflat : ∀S,(fourier (fun x=>bitSign (f x)) S)^2=1/(2:ℝ)^n) :
    1/(2*((2:ℝ)^n+1))≤parallelError n q f := by
  apply le_csInf (parallelFeasibleErrors_nonempty n q f)
  rintro e ⟨he,m,hm,v,hv,G,herr⟩
  obtain ⟨u,E,hu,hunit,hE,hEc,hp⟩ := bit_batch_canonical_measurement n q m v hv G
  apply bent_canonical_error_lower hq u hunit E hE hEc f hflat e
  intro x
  have hh := herr x
  cases hf : f x with
  | true => simpa [batchWrongProbability,hf,hp x] using hh
  | false =>
    have hmass := batchOutputMass_bit_sum_one n q m v hv G x
    rw [hp x] at hmass
    simp only [batchWrongProbability,hf,Bool.false_eq_true,ite_false] at hh
    simp only [hf,Bool.false_eq_true,ite_false]
    linarith

/-- The lower half of the paper's exact one-missing-character formula for
the explicit symmetric bent Boolean function. -/
theorem parallelError_symmetricBent_one_missing_lower (n : ℕ) (hn : 0<n) (heven : Even n) :
    1/(2*((2:ℝ)^n+1))≤parallelError n (n-1) (symmetricBentFunction n) := by
  exact parallelError_bent_lower (by omega) (symmetricBentFunction n)
    (symmetricBentFunction_flat heven)

#print axioms parallelError_bent_lower
#print axioms parallelError_symmetricBent_one_missing_lower
end AiMath.Quantum
