module

public import AiMath.QuantumAddressedNoiseKernel

@[expose] public section

namespace AiMath.Quantum

/-- Small-set expansion for any function taking values in [0,1].
This also covers the average of an indicator over independent address bits. -/
theorem cubeNoise_small_set_sq {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (f : Cube n → ℝ) (hf : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    noiseMean (fun x => (cubeNoise n s f x)^2) ≤
      (noiseMean f)^(2/(1+s^2)) := by
  have hr : 1 ≤ 1+s^2 := by nlinarith [sq_nonneg s]
  have h := (cubeNoise_hypercontractive hs hs1 f hf).trans
    (noiseMean_mono fun x => Real.rpow_le_self_of_le_one (hf x) (hf1 x) hr)
  have h' := Real.rpow_le_rpow (Real.rpow_nonneg (noiseMean_nonneg (fun x => sq_nonneg _)) _) h (show 0 ≤ 2/(1+s^2) by positivity)
  have he : (1+s^2)/2*(2/(1+s^2))=1 := by field_simp
  simpa only [← Real.rpow_mul (noiseMean_nonneg (fun x => sq_nonneg _)),he,Real.rpow_one] using h'

/-- The squared relative L² norm of a noisy indicator shrinks with its density. -/
theorem cubeNoise_small_set_relative {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (f : Cube n → ℝ) (hf : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hmean : 0 < noiseMean f) :
    noiseMean (fun x => (cubeNoise n s f x)^2)/noiseMean f ≤
      (noiseMean f)^((1-s^2)/(1+s^2)) := by
  apply (div_le_iff₀ hmean).mpr
  have he : (1-s^2)/(1+s^2)+1=2/(1+s^2) := by field_simp; ring
  rw [← Real.rpow_add_one hmean.ne',he]
  exact cubeNoise_small_set_sq hs hs1 f hf hf1

/-- The same small-set bound for independent Bernoulli coordinate flips. -/
theorem biased_noise_small_set_sq {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp2 : p ≤ 1/2)
    (f : Cube n → ℝ) (hf : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    noiseMean (fun x => (biasedMean p (fun y => f (cubeTranslate y x)))^2) ≤
      (noiseMean f)^(2/(1+(1-2*p)^2)) := by
  simpa only [cubeNoise_eq_biasedMean] using cubeNoise_small_set_sq
    (show 0 ≤ 1-2*p by linarith) (show 1-2*p ≤ 1 by linarith) f hf hf1

 theorem noise_bernoulli_exponent {p : ℝ} (hp : 0 ≤ p) (hp2 : p ≤ 1/2) :
    1+p ≤ 2/(1+(1-2*p)^2) := by
  apply (le_div_iff₀ (by positivity : 0 < 1+(1-2*p)^2)).mpr
  have h : p^2 ≤ 1/4 := by nlinarith
  nlinarith [mul_nonneg hp (show 0 ≤ 1-2*p^2 by linarith)]

/-- A simpler Bernoulli small-set bound, sufficient for the asymptotic
addressed-parity construction without variable exponents in the conclusion. -/
theorem biased_noise_small_set_power {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp2 : p ≤ 1/2)
    (f : Cube n → ℝ) (hf : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    noiseMean (fun x => (biasedMean p (fun y => f (cubeTranslate y x)))^2) ≤
      (noiseMean f)^(1+p) := by
  apply (biased_noise_small_set_sq hp hp2 f hf hf1).trans
  have h1 : noiseMean f ≤ 1 := by
    have h := noiseMean_mono hf1
    have he : noiseMean (fun _ : Cube n => (1:ℝ))=1 := by
      simp [noiseMean,Fintype.card_pi,Fintype.card_bool]
    exact h.trans_eq he
  exact Real.rpow_le_rpow_of_exponent_ge' (noiseMean_nonneg hf) h1
    (by linarith : 0 ≤ 1+p) (noise_bernoulli_exponent hp hp2)

#print axioms biased_noise_small_set_power
end AiMath.Quantum
