module

public import AiMath.QuantumQueryBatchUpperTransfer
public import AiMath.QuantumQueryBatchUpperEffect
public import AiMath.QuantumQueryProjectionMeasurement

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators MatrixOrder
open Matrix

/-- Any valid binary effect on the complete-input-space projection columns
is realized by a literal simultaneous bit-query algorithm. This transfers an
arbitrary pointwise measurement bound, not only the interrogation effect. -/
theorem parallel_projection_measurement_feasible (n q : ℕ) (f : Cube n→Bool)
    (E : Matrix (Cube n) (Cube n) ℝ) (hE : E.PosSemidef) (hEc : (1-E).PosSemidef)
    (e : ℝ) (he : 0≤e)
    (herr : ∀x,(if f x then
      projectionColumnState n q x ⬝ᵥ((1-E)*ᵥprojectionColumnState n q x) else
      projectionColumnState n q x ⬝ᵥ(E*ᵥprojectionColumnState n q x))≤e) :
    e∈parallelFeasibleErrors false n q f := by
  let u : RetainedFourier n q→ℝ := fun _=>retainedUniformWeight n q
  let T := cutoffWalshEmbedding n q
  let C := T.transpose*E*T
  have hunit : ∑S,(u S)^2=1 := retainedUniformWeight_unit n q
  obtain ⟨hC,hCc⟩ := cutoffWalsh_compressed_effect n q E hE hEc
  have hCC : (1-(1-C)).PosSemidef := by simpa only [sub_sub_cancel] using hC
  have hp (D : Matrix (Cube n) (Cube n) ℝ) (x : Cube n) :
      canonicalParallelAcceptance q (T.transpose*D*T) u x=
        projectionColumnState n q x ⬝ᵥ(D*ᵥprojectionColumnState n q x) := by
    change canonicalParallelState q u x ⬝ᵥ((T.transpose*D*T)*ᵥcanonicalParallelState q u x)=_
    rw [←cutoffWalsh_Born n q D,cutoffWalshEmbedding_projection]
    rfl
  have hcomp : T.transpose*(1-E)*T=1-C := by
    dsimp [C,T]
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,cutoffWalshEmbedding_isometry]
  apply canonical_parallel_error_feasible n q f u hunit (1-C) hCc hCC e he
  intro x
  have hx := herr x
  cases hf : f x with
  | true =>
    simp only [hf,ite_true] at hx ⊢
    rw [←hcomp,hp]
    exact hx
  | false =>
    simp only [hf,Bool.false_eq_true,ite_false] at hx ⊢
    rw [canonicalParallelAcceptance_complement q C u hunit]
    have heq : canonicalParallelAcceptance q C u x=
      projectionColumnState n q x ⬝ᵥ(E*ᵥprojectionColumnState n q x) := hp E x
    rw [heq]
    linarith

 theorem parallelError_le_projection_measurement (n q : ℕ) (f : Cube n→Bool)
    (E : Matrix (Cube n) (Cube n) ℝ) (hE : E.PosSemidef) (hEc : (1-E).PosSemidef)
    (e : ℝ) (he : 0≤e)
    (herr : ∀x,(if f x then
      projectionColumnState n q x ⬝ᵥ((1-E)*ᵥprojectionColumnState n q x) else
      projectionColumnState n q x ⬝ᵥ(E*ᵥprojectionColumnState n q x))≤e) :
    parallelError n q f≤e :=
  csInf_le (parallelFeasibleErrors_bddBelow false n q f)
    (parallel_projection_measurement_feasible n q f E hE hEc e he herr)

#print axioms parallelError_le_projection_measurement
end AiMath.Quantum
