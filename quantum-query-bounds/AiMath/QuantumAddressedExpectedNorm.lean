module

public import AiMath.QuantumAddressedExpected
public import AiMath.QuantumAddressedTail
public import AiMath.QuantumAddressedNoiseSmallSet

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators symmDiff
open Matrix

noncomputable def addressedAverage (m k : ℕ) (h : Finset (Fin (m+k)) → ℝ)
    (x : Cube k) : ℝ := ((2:ℝ)^m)⁻¹ * ∑ T : Finset (Fin m),
      h (addressedFrequency T ((cubeSubsetEquiv k) x))

@[simp] theorem addressed_subset_translate {k : ℕ} (x y : Cube k) :
    cubeSubsetEquiv k (cubeTranslate y x) = cubeSubsetEquiv k x ∆ cubeSubsetEquiv k y := by
  ext i
  cases hx : x i <;> cases hy : y i <;>
    simp [cubeSubsetEquiv,cubeTranslate,Finset.mem_symmDiff,hx,hy]

theorem addressed_expected_noise (m k : ℕ) (p : ℝ)
    (h : Finset (Fin (m+k)) → ℝ) (T : Finset (Fin m)) (x : Cube k) :
    (addressedExpectedKernel m k p *ᵥ h) (addressedFrequency T ((cubeSubsetEquiv k) x)) =
      biasedMean p (fun y => addressedAverage m k h (cubeTranslate y x)) := by
  rw [addressed_expected_action]
  simp only [biasedMean,addressedAverage,addressed_subset_translate,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro U _
  ring

theorem addressed_average_mean (m k : ℕ) (h : Finset (Fin (m+k)) → ℝ) :
    noiseMean (addressedAverage m k h) = ((2:ℝ)^(m+k))⁻¹ * ∑ W, h W := by
  have he := (addressedFrequencyEquiv m k).sum_comp h
  rw [Fintype.sum_prod_type] at he
  have hy : (∑ y : Cube k, ∑ U : Finset (Fin m), h (addressedFrequency U (cubeSubsetEquiv k y))) =
      ∑ W, h W := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ U : Finset (Fin m), ∑ S : Finset (Fin k), h (addressedFrequency U S) := by
        apply Finset.sum_congr rfl
        intro U _
        exact (cubeSubsetEquiv k).sum_comp (fun S : Finset (Fin k) => h (addressedFrequency U S))
      _ = _ := he
  simp only [noiseMean,addressedAverage,← Finset.mul_sum]
  rw [hy]
  simp only [Cube,Fintype.card_pi,Fintype.card_bool,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,pow_add,_root_.mul_inv_rev]
  ring

theorem addressed_average_bounds (m k : ℕ) (h : Finset (Fin (m+k)) → ℝ)
    (h0 : ∀ W, 0 ≤ h W) (h1 : ∀ W, h W ≤ 1) (x : Cube k) :
    0 ≤ addressedAverage m k h x ∧ addressedAverage m k h x ≤ 1 := by
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun U _ => h0 _)
  · have hh := Finset.sum_le_sum (s:=Finset.univ) (fun U _ => h1 (addressedFrequency U (cubeSubsetEquiv k x)))
    have he : (∑ _U : Finset (Fin m), (1:ℝ)) = (2:ℝ)^m := by simp
    rw [he] at hh
    apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ ((2:ℝ)^m)⁻¹)).trans_eq
    simp

theorem addressed_expected_norm (m k : ℕ) (p : ℝ) (h : Finset (Fin (m+k)) → ℝ) :
    (∑ W, ((addressedExpectedKernel m k p *ᵥ h) W)^2) =
      (2:ℝ)^(m+k) * noiseMean
        (fun x => (biasedMean p (fun y => addressedAverage m k h (cubeTranslate y x)))^2) := by
  have he := (addressedFrequencyEquiv m k).sum_comp
    (fun W => ((addressedExpectedKernel m k p *ᵥ h) W)^2)
  rw [← he,Fintype.sum_prod_type]
  have hs (T : Finset (Fin m)) :
      (∑ S : Finset (Fin k),
        ((addressedExpectedKernel m k p *ᵥ h) (addressedFrequency T S))^2) =
      ∑ x : Cube k, (biasedMean p (fun y => addressedAverage m k h (cubeTranslate y x)))^2 := by
    rw [← (cubeSubsetEquiv k).sum_comp
      (fun S => ((addressedExpectedKernel m k p *ᵥ h) (addressedFrequency T S))^2)]
    simp_rw [addressed_expected_noise]
  change (∑ T : Finset (Fin m), ∑ S : Finset (Fin k),
    ((addressedExpectedKernel m k p *ᵥ h) (addressedFrequency T S))^2) = _
  simp_rw [hs]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,noiseMean]
  simp only [Cube,Fintype.card_finset,Fintype.card_pi,Fintype.card_bool,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat,Finset.prod_const,Finset.card_univ,pow_add]
  field_simp

/-- The expected noise kernel has a small relative norm on the actual
missing-frequency indicator. -/
theorem addressed_expected_missing_bound {m k q : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp2 : p ≤ 1/2) :
    (∑ W, ((addressedExpectedKernel m k p *ᵥ addressedMissingIndicator (m+k) q) W)^2) ≤
      Fintype.card (MissingFourier (m+k) q) * (missingFraction (m+k) q)^p := by
  let h := addressedMissingIndicator (m+k) q
  have h0 (W) : 0 ≤ h W := by simp [h,addressedMissingIndicator]; split_ifs <;> norm_num
  have h1 (W) : h W ≤ 1 := by simp [h,addressedMissingIndicator]; split_ifs <;> norm_num
  have hb := addressed_average_bounds m k h h0 h1
  have hn := biased_noise_small_set_power hp hp2 (addressedAverage m k h)
    (fun x => (hb x).1) (fun x => (hb x).2)
  have hm : noiseMean (addressedAverage m k h) = missingFraction (m+k) q := by
    rw [addressed_average_mean]
    unfold missingFraction
    have he : (∑ W, h W) = Fintype.card (MissingFourier (m+k) q) := by
      have hh := addressed_missing_norm (m+k) q
      simpa only [h,addressedMissingIndicator,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0)] using hh
    rw [he]
    ring
  rw [hm] at hn
  rw [addressed_expected_norm]
  apply (mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq
  rw [Real.rpow_one_add' (missingFraction_nonneg _ _) (by linarith : 1+p ≠ 0)]
  unfold missingFraction
  field_simp

#print axioms addressed_expected_missing_bound
end AiMath.Quantum
