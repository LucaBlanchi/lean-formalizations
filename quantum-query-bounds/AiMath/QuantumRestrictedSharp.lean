module

/- Sharpened barrier schedule based on Formal Papers, Apache-2.0.
See third-party/formal-papers for upstream source and provenance. -/
public import AiMath.QuantumRestrictedSharpInduction

@[expose] public section
namespace AiMath.Quantum
open scoped BigOperators ComplexOrder InnerProductSpace Matrix
theorem restricted_sharp_bessel
    {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {d : ℕ} (hd : 1 ≤ d) {v : Fin d → H} (hunit : ∀ j : Fin d, ‖v j‖ = 1)
    {B : ℝ} (hB : 0 < B) (hbessel : ∀ x : H, ∑ j : Fin d, ‖⟪x, v j⟫_𝕜‖ ^ 2 ≤ B * ‖x‖ ^ 2) :
    ∃ σ : Finset (Fin d),
      ⌊(d : ℝ) / (4 * B)⌋₊ ≤ σ.card ∧
        ∀ a : Fin d → 𝕜, (1 / 4 : ℝ) * ∑ j ∈ σ, ‖a j‖ ^ 2 ≤ ‖∑ j ∈ σ, a j • v j‖ ^ 2 := by
  let k : ℕ := ⌊(d : ℝ) / (4 * B)⌋₊
  let b : ℕ → ℝ := fun t ↦ 1 / 2 - (t : ℝ) * (B / (d : ℝ))
  obtain ⟨f, hPD, _⟩ := restricted_sharp_induction (𝕜 := 𝕜) hd hunit hB hbessel k le_rfl
  let σ : Finset (Fin d) := Finset.univ.map f
  refine ⟨σ, by simp [σ,k], fun a ↦ ?_⟩
  have hdpos : (0 : ℝ) < d := by positivity
  have hk : (k : ℝ) ≤ (d : ℝ) / (4 * B) := Nat.floor_le (by positivity)
  have hprod := mul_le_mul_of_nonneg_right hk (div_pos hB hdpos).le
  have hcancel : (d : ℝ) / (4 * B) * (B / (d : ℝ)) = 1 / 4 := by
    field_simp [hB.ne',hdpos.ne'] <;> ring
  rw [hcancel] at hprod
  have hbk : (1 / 4 : ℝ) ≤ b k := by dsimp [b]; linarith
  have hriesz := Matrix.le_norm_sq_sum_of_posDef_gramMatrix_sub hPD (a ∘ f)
  have hsum_v : ∑ j ∈ σ, a j • v j = ∑ p : Fin k, (a ∘ f) p • (v ∘ f) p := by simp [σ]
  have hsum_a : ∑ j ∈ σ, ‖a j‖ ^ 2 = ∑ p : Fin k, ‖(a ∘ f) p‖ ^ 2 := by simp [σ]
  rw [hsum_v, hsum_a]
  exact (mul_le_mul_of_nonneg_right hbk (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans hriesz

#print axioms restricted_sharp_bessel
end AiMath.Quantum
