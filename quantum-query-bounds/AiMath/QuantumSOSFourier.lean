module

public import AiMath.QuantumSOSComplex
public import AiMath.QuantumSOSSigningBound
public import AiMath.QuantumUnrestrictedUpper

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

 theorem cutoff_complex_image_mem (n q : ℕ) (g : Cube n → ℂ) :
    realMatrixComplexLinear (cutoffMatrix n q) g∈fourierSpace n q := by
  let c : Finset (Fin n) → ℂ := fun S =>
    (((2:ℝ)^n)⁻¹ : ℂ)*∑ y,(walsh S y : ℂ)*g y
  have hm : (∑ S ∈ cutoff n q,c S • (fun x => (walsh S x : ℂ)))∈fourierSpace n q := by
    apply Submodule.sum_mem
    intro S hS
    exact (fourierSpace n q).smul_mem _ (character_mem_fourierSpace S (by simpa [cutoff] using hS))
  convert hm using 1
  ext x
  simp only [realMatrixComplexLinear,cutoffMatrix,cutoffKernel,Complex.ofReal_mul,
    Complex.ofReal_sum,Complex.ofReal_inv,Complex.ofReal_pow,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,c,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro y _
  ring

 theorem cutoff_complex_fixed_iff (n q : ℕ) (g : Cube n → ℂ) :
    realMatrixComplexLinear (cutoffMatrix n q) g=g ↔g∈fourierSpace n q := by
  constructor
  · intro h
    rw [← h]
    exact cutoff_complex_image_mem n q g
  · exact cutoffMatrix_fixes_complex g

 theorem cutoff_one_mem (n q : ℕ) :
    (fun _ : Cube n => (1:ℝ))∈LinearMap.range (cutoffMatrix n q).mulVecLin := by
  refine ⟨fun _ => 1,?_⟩
  ext x
  have h := congrFun (cutoffProjection_character n q ∅ (by simp [cutoff])) x
  change (∑ y,cutoffKernel n q x y*1)=1
  simpa [cutoffProjection_kernel] using h

/-- The paper's literal low-degree complex-modulus cone equals the real cone
used by the finite-dimensional separation and signing proofs. -/
theorem fourier_complexSOS_iff (n q : ℕ) (p : Cube n → ℝ) :
    (∃(m : ℕ)(v : Fin m → Cube n → ℂ),(∀j,v j∈fourierSpace n q) ∧
      ∀x,p x=∑j,Complex.normSq (v j x)) ↔
    isSOS (LinearMap.range (cutoffMatrix n q).mulVecLin) p := by
  rw [← isComplexSOS_iff _ (cutoffKernel_idempotent n q)]
  unfold isComplexSOS
  simp only [cutoff_complex_fixed_iff]

 theorem quantum_sos_dual_formula (n q : ℕ) :
    ∃ l∈normalizedSOSDual (LinearMap.range (cutoffMatrix n q).mulVecLin),
      worstSOSError (LinearMap.range (cutoffMatrix n q).mulVecLin)=negativeMass l ∧
      ∀a∈normalizedSOSDual (LinearMap.range (cutoffMatrix n q).mulVecLin),
        negativeMass a≤negativeMass l :=
  worstSOSError_dual_formula _ (cutoffKernel_isSymm n q).eq
    (cutoffKernel_idempotent n q) (cutoff_one_mem n q)

 theorem quantum_sos_upper_of_pos (n q : ℕ) (hg : 0<missingFraction n q) :
    worstSOSError (LinearMap.range (cutoffMatrix n q).mulVecLin)≤
      (missingFraction n q)^2/((missingFraction n q)^2+(1-missingFraction n q)^2) := by
  obtain ⟨l,hl,heq,_⟩ := quantum_sos_dual_formula n q
  rw [heq]
  apply negativeMass_projection_upper _ (cutoffKernel_isSymm n q).eq
    (cutoffKernel_idempotent n q) _ hg
  · linarith [retainedFraction_pos n q,retainedFraction_complement n q]
  · intro x
    change cutoffKernel n q x x=_
    rw [cutoffKernel_diagonal]
    change retainedFraction n q=1-missingFraction n q
    linarith [retainedFraction_complement n q]
  · exact hl.2
  · exact hl.1

#print axioms fourier_complexSOS_iff
#print axioms quantum_sos_upper_of_pos
end AiMath.Quantum
