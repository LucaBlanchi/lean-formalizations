module

public import AiMath.QuantumAddressedOperator
public import AiMath.QuantumAddressedAutocorrelation
public import AiMath.QuantumAddressedDiscrepancy
public import AiMath.QuantumAddressedSampling

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators symmDiff
open Matrix

noncomputable def addressedExpectedKernel (m k : ℕ) (p : ℝ) :
    Matrix (Finset (Fin (m+k))) (Finset (Fin (m+k))) ℝ := fun W Z =>
  ((2:ℝ)^m)⁻¹ * biasedWordWeight p ((cubeSubsetEquiv k).symm
    (((addressedFrequencyEquiv m k).symm W).2 ∆ ((addressedFrequencyEquiv m k).symm Z).2))

noncomputable def addressedExpectedMultiplier (m k : ℕ) (p : ℝ) (z : Cube (m+k)) : ℝ :=
  let v := (addressedCubeEquiv m k).symm z
  if v.1 = fun _ => false then (1-2*p)^((cubeSubsetEquiv k) v.2).card else 0

/-- The expected operator is address averaging followed by Bernoulli noise
on the data frequencies. -/
theorem addressed_expected_action (m k : ℕ) (p : ℝ)
    (h : Finset (Fin (m+k)) → ℝ) (T : Finset (Fin m)) (S : Finset (Fin k)) :
    (addressedExpectedKernel m k p *ᵥ h) (addressedFrequency T S) =
      ((2:ℝ)^m)⁻¹ * ∑ U : Finset (Fin m), biasedMean p
        (fun y : Cube k => h (addressedFrequency U (S ∆ cubeSubsetEquiv k y))) := by
  have hh := Equiv.sum_comp (addressedFrequencyEquiv m k)
    (fun W => addressedExpectedKernel m k p (addressedFrequency T S) W*h W)
  change (∑ W, addressedExpectedKernel m k p (addressedFrequency T S) W*h W) = _
  rw [← hh,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro U _
  have he (V : Finset (Fin k)) :
      addressedExpectedKernel m k p (addressedFrequency T S) (addressedFrequency U V) =
        ((2:ℝ)^m)⁻¹ * biasedWordWeight p ((cubeSubsetEquiv k).symm (S ∆ V)) := by
    change ((2:ℝ)^m)⁻¹*biasedWordWeight p
      (((cubeSubsetEquiv k).symm
        (((addressedFrequencyEquiv m k).symm ((addressedFrequencyEquiv m k) (T,S))).2 ∆
        ((addressedFrequencyEquiv m k).symm ((addressedFrequencyEquiv m k) (U,V))).2))) = _
    simp
  change (∑ V : Finset (Fin k), addressedExpectedKernel m k p (addressedFrequency T S)
    (addressedFrequency U V)*h (addressedFrequency U V)) = _
  simp_rw [he,mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  have ht := Equiv.sum_comp ((cubeSubsetEquiv k).trans (addressedDataShift S))
    (fun V => biasedWordWeight p ((cubeSubsetEquiv k).symm (S ∆ V))*h (addressedFrequency U V))
  simpa only [Equiv.trans_apply,addressedDataShift,Equiv.coe_fn_mk,
    symmDiff_symmDiff_cancel_left,Equiv.symm_apply_apply,biasedMean] using ht.symm

private theorem sum_address_char (m : ℕ) (a : Cube m) :
    ∑ U : Finset (Fin m), walsh U a = if a = fun _ => false then (2:ℝ)^m else 0 := by
  have hh := walsh_dual_orthogonality a (fun _ => false)
  simpa [walsh,bitSign] using hh

private theorem mean_data_char (k : ℕ) (p : ℝ) (z : Cube k) :
    biasedMean p (fun y => walsh (cubeSubsetEquiv k y) z) =
      (1-2*p)^((cubeSubsetEquiv k) z).card := by
  have hh := biased_walsh_mean k p ((cubeSubsetEquiv k) z)
  have he (y : Cube k) : walsh (cubeSubsetEquiv k y) z = walsh (cubeSubsetEquiv k z) y := by
    simpa using walsh_pairing_symmetric (cubeSubsetEquiv k y) (cubeSubsetEquiv k z)
  simpa only [biasedMean,finiteMean,he] using hh

theorem addressed_expected_character (m k : ℕ) (p : ℝ) (z : Cube (m+k))
    (W : Finset (Fin (m+k))) :
    (addressedExpectedKernel m k p *ᵥ (fun Z => walsh Z z)) W =
      addressedExpectedMultiplier m k p z * walsh W z := by
  obtain ⟨⟨T,S⟩,rfl⟩ := (addressedFrequencyEquiv m k).surjective W
  obtain ⟨⟨a,y⟩,rfl⟩ := (addressedCubeEquiv m k).surjective z
  change (addressedExpectedKernel m k p *ᵥ _) (addressedFrequency T S) =
    addressedExpectedMultiplier m k p (addressedCubeEquiv m k (a,y))*
      walsh (addressedFrequency T S) (addressedCubeEquiv m k (a,y))
  rw [addressed_expected_action]
  simp only [walsh_addressedFrequency,walsh_mul,addressedExpectedMultiplier,
    Equiv.symm_apply_apply]
  have he (U) : biasedMean p (fun w : Cube k => walsh U a *
      (walsh S y*walsh (cubeSubsetEquiv k w) y)) =
      walsh U a * walsh S y * (1-2*p)^((cubeSubsetEquiv k) y).card := by
    have hh := mean_data_char k p y
    unfold biasedMean at hh
    calc
      _ = (walsh U a*walsh S y)*∑ w,biasedWordWeight p w*walsh (cubeSubsetEquiv k w) y := by
        unfold biasedMean
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w _
        ring
      _ = _ := by rw [hh]
  simp_rw [he]
  rw [← Finset.sum_mul,← Finset.sum_mul,sum_address_char]
  split_ifs
  · simp_all [walsh,bitSign]
    field_simp
  · simp_all

/-- Diagonalization identifies the expected physical Fourier kernel with
its explicit multiplier comparison matrix. -/
theorem addressed_expected_diagonalization (m k : ℕ) (p : ℝ) :
    addressedExpectedKernel m k p = addressedSpectralKernel (addressedExpectedMultiplier m k p) := by
  let E := addressedExpectedKernel m k p
  let H := walshMatrix (m+k)
  let D := diagonal (fun T => addressedExpectedMultiplier m k p ((cubeSubsetEquiv (m+k)).symm T))
  have hh : E*H=H*D := by
    ext S T
    have hl : (E*H) S T = (Real.sqrt ((2:ℝ)^(m+k)))⁻¹ *
        (E *ᵥ (fun A => walsh A ((cubeSubsetEquiv (m+k)).symm T))) S := by
      change (∑ A, E S A*walshMatrix (m+k) A T) = _
      simp only [Matrix.mulVec,dotProduct]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A _
      rw [walshMatrix,walsh_pairing_symmetric T A]
      ring
    rw [hl,addressed_expected_character,Matrix.mul_diagonal]
    simp only [H,walshMatrix]
    rw [walsh_pairing_symmetric T S]
    ring
  calc
    E = E*(H*H.transpose) := by rw [walshMatrix_orthogonal_rows,Matrix.mul_one]
    _ = (E*H)*H.transpose := by rw [Matrix.mul_assoc]
    _ = (H*D)*H.transpose := by rw [hh]
    _ = _ := rfl

#print axioms addressed_expected_diagonalization
end AiMath.Quantum
