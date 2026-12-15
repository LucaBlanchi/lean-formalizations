module

public import Matrices.FixedFrameCount
public import Matrices.DiagonalTsum
public import Matrices.TwoBlockAverageBound

@[expose] public section


namespace Matrices
open Matrix Real
open scoped ENNReal

namespace ReducedFrame
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {v w : Fin (n+1) → E} {u : Fin (n+1) → Fin (n+1) → ℝ}
    {c T : ℝ}

theorem fixed_count_conjugate (h : ReducedFrame v w u) (hc : 0 ≤ c) (hT : 1 ≤ T)
    (s : Finset (Matrix (Fin (n+1)) (Fin (n+1)) ℤ))
    (p : Polynomial ℚ)
    (hchar : ∀ B ∈ s, (B.map (Int.castRingHom ℚ)).charpoly = p)
    (hs : ∀ B ∈ s, frob ((diagonal (fun i => ‖w i‖) * Matrix.of u) *
      B.map (Int.cast : ℤ → ℝ) * (diagonal (fun i => ‖w i‖) * Matrix.of u)⁻¹) ≤ c*T) :
    (∏ i, ∏ j with i < j, ‖w i‖ / ‖w j‖) * (s.card : ℝ) ≤
      fixedBlockConstant (n+1) (2^n) c * T^((n+1)^2-(n+1)) *
      ∏ i : Fin n, max T⁻¹ (exp (-((gapCoordinates n (fun j => log ‖w j‖)).2 i))) := by
  obtain ⟨V,_,hi,_⟩ := unit_triangular_inverse (U := Matrix.of u) h.diag h.lower
  have he : (diagonal (fun i => ‖w i‖) * Matrix.of u)⁻¹ =
      V * diagonal (fun i => ‖w i‖⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (Matrix.of u), hi, Matrix.mul_one,
      diagonal_mul_diagonal]
    simp [h.nz]
  simp only [he] at hs
  exact h.fixed_count_block hc hT hi s p hchar hs


theorem fixed_diagonal_tsum (h : ReducedFrame v w u) (hc : 0 ≤ c) (hT : 1 ≤ T)
    (p : Polynomial ℚ) :
    ENNReal.ofReal (∏ i, ∏ j with i<j, ‖w i‖/‖w j‖) *
      (∑' B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ,
        {B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ |
          (B.map (Int.castRingHom ℚ)).charpoly = p}.indicator
          (fun B => frobIndicator (c*T)
            ((diagonal (fun i => ‖w i‖) * Matrix.of u) * B.map (Int.cast : ℤ → ℝ) *
              (diagonal (fun i => ‖w i‖) * Matrix.of u)⁻¹)) B) ≤
    ENNReal.ofReal (fixedBlockConstant (n+1) (2^n) c * T^((n+1)^2-(n+1)) *
      ∏ i : Fin n, max T⁻¹ (exp (-((gapCoordinates n (fun j => log ‖w j‖)).2 i)))) := by
  classical
  let s := (h.diagonal_finite hc hT).toFinset.filter fun B =>
    (B.map (Int.castRingHom ℚ)).charpoly = p
  have hs := h.fixed_count_conjugate hc hT s p
    (fun B hB => (Finset.mem_filter.mp hB).2)
    (fun B hB => by simpa only [Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using
      (Finset.mem_filter.mp hB).1)
  have hn := Finset.prod_nonneg (s := Finset.univ) fun i _ =>
    Finset.prod_nonneg (s := Finset.univ.filter (i<·)) fun j _ =>
      div_nonneg (norm_nonneg (w i)) (norm_nonneg (w j))
  have he := ENNReal.ofReal_le_ofReal hs
  rw [ENNReal.ofReal_mul hn,ENNReal.ofReal_natCast] at he
  rw [tsum_eq_sum (s := s)]
  · convert he using 2
    refine (Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞)) ?_).trans (by simp)
    intro B hB
    obtain ⟨hb,hp⟩ := Finset.mem_filter.mp hB
    have hb' := hb
    simp only [Set.Finite.mem_toFinset,Set.mem_ofPred_eq] at hb'
    simp [frobIndicator,Set.indicator,hb']
    exact hp
  · intro B hB
    have hn' : ¬ (frob ((diagonal (fun i => ‖w i‖) * Matrix.of u) *
        B.map (Int.cast : ℤ → ℝ) * (diagonal (fun i => ‖w i‖) * Matrix.of u)⁻¹) ≤ c*T ∧
        (B.map (Int.castRingHom ℚ)).charpoly = p) := by
      simpa only [s,Finset.mem_filter,Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using hB
    simp only [Set.indicator]
    split_ifs with hp
    · unfold frobIndicator
      simp only [Set.indicator]
      split_ifs with hb
      · exact (hn' ⟨hb,hp⟩).elim
      · rfl
    · rfl

end ReducedFrame
end Matrices
