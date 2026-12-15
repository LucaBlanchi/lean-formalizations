module

public import Matrices.FixedBlockFrob
public import Matrices.FrameBounds

@[expose] public section


namespace Matrices.ReducedFrame
open Matrix Real

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {v w : Fin (n+1) → E} {u : Fin (n+1) → Fin (n+1) → ℝ}

theorem fixed_count_block (h : ReducedFrame v w u) {c T : ℝ} (hc : 0 ≤ c) (hT : 1 ≤ T)
    {V : Matrix (Fin (n+1)) (Fin (n+1)) ℝ} (hinv : Matrix.of u * V = 1)
    (s : Finset (Matrix (Fin (n+1)) (Fin (n+1)) ℤ))
    (p : Polynomial ℚ)
    (hchar : ∀ B ∈ s, (B.map (Int.castRingHom ℚ)).charpoly = p)
    (hs : ∀ B ∈ s, frob ((diagonal (fun i => ‖w i‖) * Matrix.of u) *
      B.map (Int.cast : ℤ → ℝ) * (V * diagonal (fun k => ‖w k‖⁻¹))) ≤ c*T) :
    (∏ i, ∏ j with i < j, ‖w i‖ / ‖w j‖) * (s.card : ℝ) ≤
      fixedBlockConstant (n+1) (2^n) c * T^((n+1)^2-(n+1)) *
      ∏ i : Fin n, max T⁻¹ (exp (-((gapCoordinates n (fun j => log ‖w j‖)).2 i))) := by
  have hp (i) := norm_pos_iff.mpr (h.nz i)
  have hg (i j : Fin (n+1)) (hij : i ≤ j) : ‖w i‖ / ‖w j‖ ≤ (2:ℝ)^n := by
    apply (div_le_iff₀ (hp j)).mpr
    exact (h.norm_w_le hij).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega)) (hp j).le)
  have hb (i j) : |u i j| ≤ 1 := by
    rcases lt_trichotomy i j with hij|rfl|hji
    · linarith [h.upper i j hij]
    · simp [h.diag]
    · simp [h.lower i j hji]
  exact fixed_block_frob (fun i => ‖w i‖) hp (one_le_pow₀ (by norm_num)) hc hT hg
    (U := Matrix.of u) (fun {_ _} hij => h.lower _ _ hij) h.diag hb hinv s p hchar hs
end Matrices.ReducedFrame
