module

public import AiMath.QuantumParallelSpectral
public import AiMath.QuantumQueryBatchUpperTransfer

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators MatrixOrder
open Matrix

 theorem parallelAverageError_le_canonical (n q : ℕ) (f : Cube n → Bool)
    (u : RetainedFourier n q → ℝ) (hu : (∑S,(u S)^2)=1)
    (E : Matrix (RetainedFourier n q) (RetainedFourier n q) ℝ)
    (hE : E.PosSemidef) (hEc : (1-E).PosSemidef) :
    parallelAverageError n q f≤canonicalAverageError (fun x => bitSign (f x)) q E u := by
  obtain ⟨m,hm,v,hv,G,hp⟩ := canonical_parallel_measurement_realized n q u hu E hE hEc
  have heq : (2:ℝ)^(-(n:ℤ))*(∑x,batchWrongProbability false f G v x)=
      canonicalAverageError (fun x => bitSign (f x)) q E u := by
    rw [canonicalAverageError_boolean]
    simp only [_root_.zpow_neg,zpow_natCast]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    cases hf : f x with
    | true => simpa [batchWrongProbability,hf] using hp x
    | false =>
      simp only [batchWrongProbability,hf,Bool.false_eq_true,ite_false]
      have hc := batchOutputMass_bit_sum_one n q m v hv G x
      rw [hp x] at hc
      linarith
  apply csInf_le (parallelAverageFeasibleErrors_bddBelow false n q f)
  refine ⟨?_,m,hm,v,hv,G,heq.le⟩
  rw [← heq]
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro x _
  unfold batchWrongProbability
  split_ifs <;> exact batchOutputMass_nonneg _ _ _ _

/-- The two displayed spectral bounds apply to the actual optimized physical
parallel uniform-input error, not merely to a conditional canonical model. -/
theorem parallel_spectral_error_bounds (n q : ℕ) (f : Cube n → Bool) :
    ∃ r : ℝ,r∈spectrum ℝ (retainedSquareKernel (fun x => bitSign (f x)) q) ∧
      (∀x∈spectrum ℝ (retainedSquareKernel (fun x => bitSign (f x)) q),x≤r) ∧
      (1-Real.sqrt r)/2≤parallelAverageError n q f ∧
      parallelAverageError n q f≤(1-r)/2 := by
  obtain ⟨r,hr,hmax,hl,G,u,hG,hGc,hu0,hu,herr⟩ :=
    canonical_spectral_error_bounds (fun x => bitSign (f x)) q (fun x => bitSign_sq (f x))
  refine ⟨r,hr,hmax,?_,?_⟩
  · apply parallelAverageError_lower_of_canonical n q f
    intro v E hv0 hv hE hEc
    exact hl E v hE hEc hv0 hv
  · exact (parallelAverageError_le_canonical n q f u hu G hG hGc).trans_eq herr

#print axioms parallel_spectral_error_bounds
end AiMath.Quantum
