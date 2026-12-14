module

public import AiMath.QuantumQueryBatchRealization
public import AiMath.QuantumQueryBatchAverage

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators MatrixOrder
open Matrix

/-- A pointwise canonical error bound gives a valid literal simultaneous-bit
query algorithm, by the proved converse realization. -/
theorem canonical_parallel_error_feasible (n q : ℕ) (f : Cube n → Bool)
    (u : RetainedFourier n q → ℝ) (hu : (∑ S,(u S)^2)=1)
    (E : Matrix (RetainedFourier n q) (RetainedFourier n q) ℝ)
    (hE : E.PosSemidef) (hEc : (1-E).PosSemidef) (e : ℝ) (he : 0≤e)
    (herr : ∀ x,(if f x then canonicalParallelAcceptance q E u x else
      1-canonicalParallelAcceptance q E u x)≤e) :
    e ∈ parallelFeasibleErrors false n q f := by
  obtain ⟨m,hm,v,hv,G,hp⟩ := canonical_parallel_measurement_realized n q u hu E hE hEc
  refine ⟨he,m,hm,v,hv,G,fun x => ?_⟩
  have hx := herr x
  have hm := batchOutputMass_bit_sum_one n q m v hv G x
  cases hf : f x with
  | true => simpa [batchWrongProbability,hf,hp x] using hx
  | false =>
    simp only [batchWrongProbability,hf,Bool.false_eq_true,ite_false]
    rw [hp x] at hm
    simp only [hf,Bool.false_eq_true,ite_false] at hx
    linarith

 theorem parallelError_le_canonical (n q : ℕ) (f : Cube n → Bool)
    (u : RetainedFourier n q → ℝ) (hu : (∑ S,(u S)^2)=1)
    (E : Matrix (RetainedFourier n q) (RetainedFourier n q) ℝ)
    (hE : E.PosSemidef) (hEc : (1-E).PosSemidef) (e : ℝ) (he : 0≤e)
    (herr : ∀ x,(if f x then canonicalParallelAcceptance q E u x else
      1-canonicalParallelAcceptance q E u x)≤e) :
    parallelError n q f≤e :=
  csInf_le (parallelFeasibleErrors_bddBelow false n q f)
    (canonical_parallel_error_feasible n q f u hu E hE hEc e he herr)

/-- The probability of the complementary canonical effect is exactly one
minus the probability of the effect, with its unit-state hypothesis proved. -/
theorem canonicalParallelAcceptance_complement {n : ℕ} (q : ℕ)
    (E : Matrix (RetainedFourier n q) (RetainedFourier n q) ℝ)
    (u : RetainedFourier n q → ℝ) (hu : (∑ S,(u S)^2)=1) (x : Cube n) :
    canonicalParallelAcceptance q (1-E) u x=1-canonicalParallelAcceptance q E u x := by
  simp only [canonicalParallelAcceptance,Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub]
  rw [canonicalParallelState_norm_square,hu]

#print axioms parallelError_le_canonical
end AiMath.Quantum
