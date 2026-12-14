module

public import AiMath.QuantumQueryPOVM

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators MatrixOrder ComplexOrder
open Matrix

/-- A real PSD matrix remains PSD when used on complex quantum amplitudes. -/
theorem real_psd_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℝ) (hE : E.PosSemidef) :
    (E.map Complex.ofReal).PosSemidef := by
  obtain ⟨W,hW⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE.nonneg
  have hw : E=W.transpose*W := by simpa [Matrix.star_eq_conjTranspose] using hW
  have he : E.map Complex.ofReal = (W.map Complex.ofReal)ᴴ*(W.map Complex.ofReal) := by
    rw [hw]
    ext i j
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [he]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Every real two-outcome effect used in the paper yields an actual complex
instrument, rather than a measurement restricted to real initial states. -/
theorem binaryInstrument_of_real_povm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℝ) (hE : E.PosSemidef) (hE' : (1-E).PosSemidef) :
    ∃ G : BinaryInstrument ι,
      G.oneᴴ*G.one=E.map Complex.ofReal ∧ G.zeroᴴ*G.zero=(1-E).map Complex.ofReal := by
  have hcomp : (1 : Matrix ι ι ℂ)-E.map Complex.ofReal = (1-E).map Complex.ofReal := by
    ext i j
    by_cases h : i=j <;> simp [Matrix.one_apply,h]
  have hposcomp : ((1 : Matrix ι ι ℂ)-E.map Complex.ofReal).PosSemidef := by
    rw [hcomp]
    exact real_psd_complex (1-E) hE'
  obtain ⟨G,h1,h0⟩ := binaryInstrument_of_povm (E.map Complex.ofReal)
    (real_psd_complex E hE) hposcomp
  exact ⟨G,h1,h0.trans hcomp⟩

/-- Real quadratic forms agree with the complex Born probabilities of any
Gram factor, on every real state vector. -/
theorem real_gram_factor_probability {ι : Type*} [Fintype ι]
    (E : Matrix ι ι ℝ) (W : Matrix ι ι ℂ) (hW : Wᴴ*W=E.map Complex.ofReal)
    (v : ι → ℝ) :
    (∑ j,Complex.normSq ((W *ᵥ (fun i => (v i : ℂ))) j)) = v ⬝ᵥ (E *ᵥ v) := by
  apply Complex.ofReal_injective
  rw [normSq_sum_gram,hW]
  simp [Matrix.mulVec,dotProduct]

 theorem binaryInstrument_of_real_povm_probabilities {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℝ) (hE : E.PosSemidef) (hE' : (1-E).PosSemidef) :
    ∃ G : BinaryInstrument ι, ∀ v : ι → ℝ,
      (∑ j,Complex.normSq ((G.one *ᵥ (fun i => (v i : ℂ))) j)) = v ⬝ᵥ (E *ᵥ v) ∧
      (∑ j,Complex.normSq ((G.zero *ᵥ (fun i => (v i : ℂ))) j)) = v ⬝ᵥ ((1-E) *ᵥ v) := by
  obtain ⟨G,h1,h0⟩ := binaryInstrument_of_real_povm E hE hE'
  exact ⟨G,fun v => ⟨real_gram_factor_probability E G.one h1 v,
    real_gram_factor_probability (1-E) G.zero h0 v⟩⟩

#print axioms binaryInstrument_of_real_povm
end AiMath.Quantum
