module

public import AiMath.QuantumConvolutionBasics
public import AiMath.QuantumCubePairing

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators symmDiff

 theorem bitSign_xor (a b : Bool) : bitSign (a ^^ b)=bitSign a*bitSign b := by
  cases a <;> cases b <;> norm_num [bitSign]

 theorem convolution_walsh_translate {n : ℕ} (S : Finset (Fin n)) (z x : Cube n) :
    walsh S (cubeTranslate z x)=walsh S x*walsh S z := by
  simp only [walsh,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i ∈ S <;> simp [h,cubeTranslate,bitSign_xor]

/-- The dual orthogonality identity sums over characters rather than inputs. -/
theorem walsh_dual_orthogonality {n : ℕ} (x y : Cube n) :
    ∑ S : Finset (Fin n), walsh S x*walsh S y =
      if x=y then (2:ℝ)^n else 0 := by
  have hpoint (S : Finset (Fin n)) (x : Cube n) :
      walsh S x=walsh ((cubeSubsetEquiv n) x) ((cubeSubsetEquiv n).symm S) := by
    simpa using walsh_pairing_symmetric S ((cubeSubsetEquiv n) x)
  calc
    (∑ S : Finset (Fin n), walsh S x*walsh S y) =
        ∑ S : Finset (Fin n), walsh ((cubeSubsetEquiv n) x) ((cubeSubsetEquiv n).symm S)*
          walsh ((cubeSubsetEquiv n) y) ((cubeSubsetEquiv n).symm S) := by
      apply Finset.sum_congr rfl
      intro S _
      rw [hpoint S x,hpoint S y]
    _ = ∑ z : Cube n,walsh ((cubeSubsetEquiv n) x) z*walsh ((cubeSubsetEquiv n) y) z :=
      Equiv.sum_comp (cubeSubsetEquiv n).symm
        (fun z : Cube n => walsh ((cubeSubsetEquiv n) x) z*walsh ((cubeSubsetEquiv n) y) z)
    _ = if x=y then (2:ℝ)^n else 0 := by
      rw [walsh_orthogonality]
      by_cases h : x=y
      · subst y; simp
      · have hh : (cubeSubsetEquiv n) x ≠ (cubeSubsetEquiv n) y :=
          (cubeSubsetEquiv n).injective.ne h
        simp [h,hh]

/-- Exact Fourier inversion, with the same normalized coefficients as the paper. -/
theorem quantum_fourier_inversion {n : ℕ} (F : Cube n → ℝ) (x : Cube n) :
    ∑ S : Finset (Fin n), fourier F S*walsh S x=F x := by
  have hN : (2:ℝ)^n ≠ 0 := by positivity
  calc
    (∑ S : Finset (Fin n), fourier F S*walsh S x) =
        ((2:ℝ)^n)⁻¹*∑ y : Cube n,F y*(∑ S : Finset (Fin n),walsh S y*walsh S x) := by
      simp only [fourier,_root_.zpow_neg,zpow_natCast,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro S _
      ring
    _ = F x := by
      simp [walsh_dual_orthogonality,mul_ite]
      field_simp [hN]

noncomputable def realAutocorrelation {n : ℕ} (F : Cube n → ℝ) (z : Cube n) : ℝ :=
  ((2:ℝ)^n)⁻¹*∑ x : Cube n,F x*F (cubeTranslate z x)

/-- Wiener–Khinchin on the finite Boolean cube, without a sign assumption on F. -/
theorem realAutocorrelation_fourier {n : ℕ} (F : Cube n → ℝ) (z : Cube n) :
    realAutocorrelation F z=∑ S : Finset (Fin n),(fourier F S)^2*walsh S z := by
  have hpoint (x : Cube n) : F x*F (cubeTranslate z x)=
      ∑ S : Finset (Fin n),(fourier F S*walsh S z)*(F x*walsh S x) := by
    rw [← quantum_fourier_inversion F (cubeTranslate z x),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    rw [convolution_walsh_translate]
    ring
  have hfour (S : Finset (Fin n)) :
      ((2:ℝ)^n)⁻¹*∑ x : Cube n,F x*walsh S x=fourier F S := by
    simp only [fourier,_root_.zpow_neg,zpow_natCast]
  have hsum (S : Finset (Fin n)) :
      ((2:ℝ)^n)⁻¹*∑ x : Cube n,(fourier F S*walsh S z)*(F x*walsh S x) =
      (fourier F S*walsh S z)*fourier F S := by
    rw [← Finset.mul_sum]
    calc
      ((2:ℝ)^n)⁻¹*((fourier F S*walsh S z)*∑ x : Cube n,F x*walsh S x) =
          (fourier F S*walsh S z)*(((2:ℝ)^n)⁻¹*∑ x : Cube n,F x*walsh S x) := by ring
      _ = _ := by rw [hfour]
  unfold realAutocorrelation
  simp_rw [hpoint]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [hsum]
  ring

#print axioms quantum_fourier_inversion
#print axioms realAutocorrelation_fourier
end AiMath.Quantum
