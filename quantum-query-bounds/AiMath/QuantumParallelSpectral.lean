module

public import AiMath.QuantumNonnegativeRayleigh
public import AiMath.QuantumWeightedTraceNorm
public import AiMath.QuantumParallelFourierBias

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators MatrixOrder
open Matrix

noncomputable def retainedSquareKernel {n : ℕ} (F : Cube n → ℝ) (q : ℕ) :
    Matrix (RetainedFourier n q) (RetainedFourier n q) ℝ :=
  fun S T => (retainedFourierMatrix F q S T)^2

/-- The displayed spectral bounds for the actual canonical model. The number
r is identified as the largest actual eigenvalue of the squared-entry kernel;
its upper error bound has a concrete nonnegative state and valid effect. -/
theorem canonical_spectral_error_bounds {n : ℕ} (F : Cube n → ℝ) (q : ℕ)
    (hF : ∀x,F x*F x=1) :
    ∃ r : ℝ,r∈spectrum ℝ (retainedSquareKernel F q) ∧
      (∀x∈spectrum ℝ (retainedSquareKernel F q),x≤r) ∧
      (∀ (G : Matrix (RetainedFourier n q) (RetainedFourier n q) ℝ)
        (u : RetainedFourier n q → ℝ),G.PosSemidef → (1-G).PosSemidef →
        (∀S,0≤u S) → (∑S,(u S)^2)=1 →
        (1-Real.sqrt r)/2≤canonicalAverageError F q G u) ∧
      ∃ (G : Matrix (RetainedFourier n q) (RetainedFourier n q) ℝ)
        (u : RetainedFourier n q → ℝ),G.PosSemidef ∧ (1-G).PosSemidef ∧
        (∀S,0≤u S) ∧ (∑S,(u S)^2)=1 ∧ canonicalAverageError F q G u=(1-r)/2 := by
  letI : Nonempty (RetainedFourier n q) :=
    Fintype.card_pos_iff.mp (retainedFourier_card_pos n q)
  let J := retainedFourierMatrix F q
  let K := retainedSquareKernel F q
  have hJ : J.IsHermitian := retainedFourierMatrix_isHermitian F q
  have hK : K.IsHermitian := by
    have ht : J.transpose=J := by simpa [Matrix.IsHermitian] using hJ
    change K.conjTranspose=K
    ext S T
    have h := congrFun (congrFun ht S) T
    simpa [K,retainedSquareKernel,Matrix.conjTranspose_apply] using congrArg (fun x : ℝ => x^2) h
  obtain ⟨r,u,hr,hmax,hu0,hu,hquad,hupper⟩ :=
    nonnegative_rayleigh_maximum K hK (fun _ _ => sq_nonneg _)
  have he (v : RetainedFourier n q → ℝ) :
      v ⬝ᵥ (K *ᵥ v)=∑S,∑T,v S*v T*(J S T)^2 := by
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,K,retainedSquareKernel]
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro T _
    ring
  refine ⟨r,hr,hmax,?_,?_⟩
  · intro G v hG hGc hv0 hv
    have hb := binary_povm_weighted_bias_square_le J G v hJ hv0 hv hG hGc
    have hq := hupper v hv
    rw [he] at hq
    have hroot := Real.le_sqrt_of_sq_le (hb.trans hq)
    rw [canonicalAverageError_eq_bias F q G v hv]
    linarith
  · have hblock := cutoff_fourier_blocks_involution F q hF
    have hdef := (block_involution_defects J (missingFourierMatrix F q)
      (crossFourierMatrix F q) hblock).1
    have hpsd : (1-J*J).PosSemidef := by
      rw [hdef]
      simpa using Matrix.posSemidef_self_mul_conjTranspose (crossFourierMatrix F q)
    let G := (1/2:ℝ) • (1+J)
    have hG := contraction_half_shift_binary J hJ hpsd
    have hbias : G+G-1=J := by dsimp [G]; module
    refine ⟨G,u,hG.1,hG.2,hu0,hu,?_⟩
    rw [canonicalAverageError_eq_bias F q G u hu,hbias,
      weighted_bias_trace_expansion J J u hJ]
    rw [he] at hquad
    have hs : (∑i,∑j,u i*u j*J i j*J i j)=r := by
      convert hquad using 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hs]

#print axioms canonical_spectral_error_bounds
end AiMath.Quantum
