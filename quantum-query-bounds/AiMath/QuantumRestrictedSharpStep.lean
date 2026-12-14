module

/- Adapted from Formal Papers, Apache-2.0; see third-party/formal-papers. -/
public import AiMath.QuantumRestrictedSharpBessel

@[expose] public section
namespace AiMath.Quantum
open scoped BigOperators ComplexOrder InnerProductSpace Matrix
theorem restricted_sharp_step {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {d t : ℕ} {v : Fin d → H} {B δ bt b' : ℝ}
    (hd : 1 ≤ d) (hB : 0 < B) (hδ : δ = B / (d : ℝ))
    (hb_diff : b' = bt - δ) (hbt : 0 < bt) (hb' : 0 < b')
    (hcurve : bt + δ * (t : ℝ) = 1 / 2)
    (hbessel : ∀ x : H, ∑ j : Fin d, ‖⟪x, v j⟫_𝕜‖ ^ 2 ≤ B * ‖x‖ ^ 2)
    (w : Fin t → H) (hPD : (Matrix.gramMatrix (𝕜 := 𝕜) w - (bt : 𝕜) • 1).PosDef)
    (hPot : Matrix.spectralBarrierPotential (Matrix.isHermitian_gramMatrix (𝕜 := 𝕜) w) bt ≤
      (t : ℝ) / bt) :
    let hG := Matrix.isHermitian_gramMatrix (𝕜 := 𝕜) w
    let U : Matrix (Fin t) (Fin t) 𝕜 := hG.eigenvectorUnitary
    let μ : Fin t → ℝ := fun r ↦ hG.eigenvalues r - b'
    let y : Fin d → Fin t → 𝕜 := fun j r ↦ ⟪∑ p : Fin t, U p r • w p, v j⟫_𝕜
    ∃ j₀ : Fin d, 0 < Matrix.arrowheadSchur μ (y j₀) (1 - b') ∧
      (∑ r : Fin t, (μ r)⁻¹) +
        (1 + ∑ r : Fin t, ‖y j₀ r‖ ^ 2 / μ r ^ 2) / Matrix.arrowheadSchur μ (y j₀) (1 - b') ≤
        ((t : ℝ) + 1) / b' := by
  intro hG U μ y
  let ψ' : ℝ := ∑ r : Fin t, (μ r)⁻¹
  let Δ : ℝ := Matrix.spectralBarrierPotential hG bt - ψ'
  let L : ℝ := ((t : ℝ) + 1) / b' - ψ'
  let score : Fin d → ℝ := fun j ↦
    1 + (∑ r : Fin t, ‖y j r‖ ^ 2 / μ r ^ 2) + L * ∑ r : Fin t, ‖y j r‖ ^ 2 / μ r
  have hs := restricted_sharp_barrier_score_le hd hB hδ hb_diff hbt hb' hcurve hbessel w hPD hPot
  have hL_pos : 0 < L := hs.1
  have hsum_le : ∑ j : Fin d, score j ≤ ∑ _j : Fin d, (L * (1 - b')) := by
    simpa [score, L, ψ', y, μ, U, hG, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] using hs.2
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_le_of_sum_le
    (s := (Finset.univ : Finset (Fin d))) ⟨⟨0, hd⟩, Finset.mem_univ _⟩ hsum_le
  have hμ : ∀ r : Fin t, 0 < μ r := fun r ↦ by
    have hν := (Matrix.posDef_sub_smul_one_iff_lt_eigenvalues hG bt).mp hPD r
    have hδ_pos : 0 < δ := by rw [hδ]; positivity
    dsimp [μ]
    linarith
  have hβ_nn : 0 ≤ ∑ r : Fin t, ‖y j₀ r‖ ^ 2 / μ r ^ 2 :=
    Finset.sum_nonneg fun r _ ↦ div_nonneg (sq_nonneg _) (pow_nonneg (hμ r).le 2)
  let s : ℝ := Matrix.arrowheadSchur μ (y j₀) (1 - b')
  have hs_mul : 1 + ∑ r : Fin t, ‖y j₀ r‖ ^ 2 / μ r ^ 2 ≤ L * s := by
    have hs_eq : s = (1 - b') - ∑ r : Fin t, ‖y j₀ r‖ ^ 2 / μ r := rfl
    rw [hs_eq]
    have hj₀' : 1 + (∑ r : Fin t, ‖y j₀ r‖ ^ 2 / μ r ^ 2) + L * ∑ r : Fin t, ‖y j₀ r‖ ^ 2 / μ r ≤
        L * (1 - b') := hj₀
    linarith
  have hs_pos : 0 < s := by
    by_contra hs_le; push Not at hs_le
    have hLs_le : L * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hL_pos.le hs_le; linarith
  have hdiv_le : (1 + ∑ r : Fin t, ‖y j₀ r‖ ^ 2 / μ r ^ 2) / s ≤ L :=
    (div_le_iff₀ hs_pos).mpr (by linarith)
  refine ⟨j₀, hs_pos, ?_⟩
  change ψ' + (1 + ∑ r : Fin t, ‖y j₀ r‖ ^ 2 / μ r ^ 2) / s ≤ ((t : ℝ) + 1) / b'
  dsimp [L] at hdiv_le
  linarith

#print axioms restricted_sharp_step
end AiMath.Quantum
