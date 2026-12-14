module

public import AiMath.QuantumAddressedNoiseScalar
public import AiMath.QuantumCube
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators

noncomputable def noiseMean {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, f i

 theorem noiseMean_nonneg {ι : Type*} [Fintype ι] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ noiseMean f := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hf i)

 theorem noiseMean_mono {ι : Type*} [Fintype ι] {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) :
    noiseMean f ≤ noiseMean g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by positivity)

 theorem noiseMean_add {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    noiseMean (fun i => f i+g i) = noiseMean f + noiseMean g := by
  simp [noiseMean,Finset.sum_add_distrib,mul_add]

 theorem noiseMean_mul {ι : Type*} [Fintype ι] (c : ℝ) (f : ι → ℝ) :
    noiseMean (fun i => c*f i) = c*noiseMean f := by
  simp [noiseMean,← Finset.mul_sum,mul_left_comm]

/-- Minkowski's inequality for normalized counting measure. -/
theorem noise_minkowski {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1 ≤ q)
    (f g : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    (noiseMean (fun i => (f i+g i)^q))^(1/q) ≤
      (noiseMean (fun i => (f i)^q))^(1/q)+(noiseMean (fun i => (g i)^q))^(1/q) := by
  have h := Real.Lp_add_le_of_nonneg Finset.univ hq (fun i _ => hf i) (fun i _ => hg i)
  unfold noiseMean
  simp only [Real.mul_rpow (by positivity : 0 ≤ (Fintype.card ι:ℝ)⁻¹)
    (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (add_nonneg (hf i) (hg i)) q)),
    Real.mul_rpow (by positivity : 0 ≤ (Fintype.card ι:ℝ)⁻¹)
      (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (hf i) q)),
    Real.mul_rpow (by positivity : 0 ≤ (Fintype.card ι:ℝ)⁻¹)
      (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (hg i) q))]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (by positivity) _)

 theorem noise_mean_power_scale {ι : Type*} [Fintype ι] {q c : ℝ} (hq : 0 < q)
    (hc : 0 ≤ c) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (noiseMean (fun i => (c*f i)^q))^(1/q) =
      c*(noiseMean (fun i => (f i)^q))^(1/q) := by
  simp_rw [Real.mul_rpow hc (hf _)]
  rw [noiseMean_mul,Real.mul_rpow (Real.rpow_nonneg hc _) (noiseMean_nonneg fun i => Real.rpow_nonneg (hf i) _),
    ← Real.rpow_mul hc,div_eq_mul_inv,one_mul,mul_inv_cancel₀ hq.ne',Real.rpow_one]

/-- The mixed-norm inequality needed to tensorize a binary L^r-to-L² channel. -/
theorem noise_mixed_norm {ι : Type*} [Fintype ι] {r : ℝ} (hr : 1 ≤ r) (hr2 : r ≤ 2)
    (f g : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    (noiseMean (fun i => (((f i)^r+(g i)^r)/2)^(2/r)))^(r/2) ≤
      ((noiseMean (fun i => (f i)^2))^(r/2)+
        (noiseMean (fun i => (g i)^2))^(r/2))/2 := by
  have hp : 0 < r := by linarith
  have hq : 1 ≤ 2/r := (le_div_iff₀ hp).mpr (by linarith)
  have he : 1/(2/r) = r/2 := by field_simp
  have hpow (x : ℝ) (hx : 0 ≤ x) : (x^r)^(2/r)=x^2 := by
    rw [← Real.rpow_mul hx,show r*(2/r)=(2:ℝ) by field_simp,Real.rpow_two]
  have h := noise_minkowski hq (fun i => (f i)^r) (fun i => (g i)^r)
    (fun i => Real.rpow_nonneg (hf i) _) (fun i => Real.rpow_nonneg (hg i) _)
  simp_rw [he,hpow _ (hf _),hpow _ (hg _)] at h
  have hs := noise_mean_power_scale (show 0 < 2/r by positivity) (by norm_num : (0:ℝ) ≤ 1/2)
    (fun i => (f i)^r+(g i)^r)
    (fun i => add_nonneg (Real.rpow_nonneg (hf i) _) (Real.rpow_nonneg (hg i) _))
  rw [he] at hs
  simp_rw [show ∀ x : ℝ, (1/2)*x = x/2 by intro x; ring] at hs
  rw [hs]
  exact div_le_div_of_nonneg_right h (by norm_num)

end AiMath.Quantum
