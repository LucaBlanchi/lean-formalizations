module

public import AiMath.QuantumSpectralTail
public import AiMath.QuantumAddressedNoiseSmallSet

@[expose] public section

namespace AiMath.Quantum
open Filter Topology

noncomputable def addressedNoiseDefect (γ p ε : ℝ) : ℝ :=
  Real.sqrt (2*(γ^p+ε^2)/p)

/-- The expected noise estimate plus a uniform multiplier approximation
suffice for the physical parallel error asymptotic, even as the gap shrinks. -/
theorem addressed_noise_limit (f : (n : ℕ) → Cube n → Bool) (q : ℕ → ℕ)
    (p ε : ℕ → ℝ)
    (hq : ∀ᶠ n in atTop, q n < n)
    (hg : Tendsto (fun n => missingFraction n (q n)) atTop (𝓝 0))
    (hratio : Tendsto (fun n =>
      (missingFraction n (q n)^(p n)+(ε n)^2)/(p n)) atTop (𝓝 0))
    (ha : ∀ᶠ n in atTop, 0 < p n ∧ p n ≤ 1 ∧
      (∀ z : Cube n, z ≠ (fun _ => false) →
        realAutocorrelation (fun x => bitSign (f n x)) z ≤ 1-p n) ∧
      spectralTailMass (fun x => bitSign (f n x)) (q n) ≤
        Fintype.card (MissingFourier n (q n)) *
          (2*(missingFraction n (q n)^(p n)+(ε n)^2))) :
    Tendsto (fun n => parallelAverageError n (q n) (f n)/(missingFraction n (q n)/2))
      atTop (𝓝 1) ∧
    Tendsto (fun n => parallelError n (q n) (f n)/(missingFraction n (q n)/2))
      atTop (𝓝 1) := by
  apply parallel_spectral_tail_limit f q (fun n => 1-p n)
    (fun n => addressedNoiseDefect (missingFraction n (q n)) (p n) (ε n)) hq hg
  · have hh := (hratio.const_mul 2).sqrt
    simpa [addressedNoiseDefect,mul_div_assoc] using hh
  · filter_upwards [ha] with n h
    refine ⟨by linarith [h.2.1],by linarith [h.1],Real.sqrt_nonneg _,h.2.2.1,?_⟩
    have he : (1-(1-p n))*(addressedNoiseDefect (missingFraction n (q n)) (p n) (ε n))^2 =
        2*(missingFraction n (q n)^(p n)+(ε n)^2) := by
      have hpos : 0 ≤ 2*(missingFraction n (q n)^(p n)+(ε n)^2)/p n :=
        div_nonneg (mul_nonneg (by norm_num) (add_nonneg
          (Real.rpow_nonneg (missingFraction_nonneg n (q n)) _) (sq_nonneg _))) h.1.le
      rw [addressedNoiseDefect,Real.sq_sqrt hpos]
      field_simp [h.1.ne'] <;> ring
    rw [he]
    exact h.2.2.2

#print axioms addressed_noise_limit
end AiMath.Quantum
