module

public import AiMath.QuantumHelstrom
public import AiMath.QuantumMatrixSpectralEffect

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

 theorem contraction_half_shift_binary (U : Matrix ι ι ℝ)
    (hU : U.IsHermitian) (hdef : (1-U*U).PosSemidef) :
    ((1/2:ℝ) • (1+U)).PosSemidef ∧
      (1-(1/2:ℝ) • (1+U)).PosSemidef := by
  have hd := (hermitian_absolute_defect_order U hU hdef).1
  have hs := hermitian_absolute_signed_parts U hU
  have hp : (1+U).PosSemidef := by
    have h := hd.add hs.2
    convert h using 1 <;> abel
  have hm : (1-U).PosSemidef := by
    have h := hd.add hs.1
    convert h using 1 <;> abel
  refine ⟨hp.smul (by norm_num),?_⟩
  have he : 1-(1/2:ℝ) • (1+U)=(1/2:ℝ) • (1-U) := by module
  rw [he]
  exact hm.smul (by norm_num)

/-- The two trace-norm inequalities for an actual Hermitian involution and
actual normalized nonnegative weights. Trace absolute value is the Hermitian
trace norm; no optimizing measurement is assumed as an input. -/
theorem weighted_absolute_trace_bounds (U : Matrix ι ι ℝ)
    (hU : U.IsHermitian) (hU2 : U*U=1) (u : ι → ℝ)
    (hu0 : ∀i,0≤u i) (hu : ∑i,(u i)^2=1) :
    (∑i,∑j,u i*u j*(U i j)^2)≤
      Matrix.trace (CFC.abs (Matrix.diagonal u*U*Matrix.diagonal u)) ∧
    Matrix.trace (CFC.abs (Matrix.diagonal u*U*Matrix.diagonal u))≤
      Real.sqrt (∑i,∑j,u i*u j*(U i j)^2) := by
  let A := Matrix.diagonal u*U*Matrix.diagonal u
  have hA : A.IsHermitian := by
    have h := Matrix.isHermitian_conjTranspose_mul_mul (Matrix.diagonal u) hU
    simpa [A] using h
  have hhalf := contraction_half_shift_binary U hU (by rw [hU2,sub_self]; exact Matrix.PosSemidef.zero)
  let G := (1/2:ℝ) • (1+U)
  have hG : G+G-1=U := by dsimp [G]; module
  have hl := binary_bias_le_absolute_trace A G hA hhalf.1 hhalf.2
  rw [hG,weighted_bias_trace_expansion U U u hU] at hl
  have hsq := fun (G' : Matrix ι ι ℝ) (hp : G'.PosSemidef) (hc : (1-G').PosSemidef) =>
    binary_povm_weighted_bias_square_le U G' u hU hu0 hu hp hc
  obtain ⟨G',hp,hc,he⟩ := hermitian_optimal_binary_bias A hA
  have hupper := hsq G' hp hc
  rw [he] at hupper
  refine ⟨?_,?_⟩
  · convert hl using 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · exact Real.le_sqrt_of_sq_le hupper

#print axioms weighted_absolute_trace_bounds
end AiMath.Quantum
