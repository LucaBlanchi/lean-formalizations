module

public import Matrices.FrameCount
public import Matrices.TwoBlockAverageBound

@[expose] public section


namespace Matrices
open Matrix Real
open scoped ENNReal

/-- A uniform cardinality bound on finite subsets implies finite support. -/
theorem finite_of_weighted_count {α : Type*} {s : Set α} {a b : ℝ} (ha : 0 < a)
    (h : ∀ t : Finset α, ↑t ⊆ s → a * t.card ≤ b) : s.Finite := by
  by_contra hinf
  obtain ⟨n,hn⟩ := exists_nat_gt (b/a)
  obtain ⟨t,ht,he⟩ := Set.Infinite.exists_subset_card_eq hinf n
  exact hn.not_ge ((le_div_iff₀ ha).mpr (by rw [mul_comm, ← he]; exact h t ht))

namespace ReducedFrame
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {v w : Fin (n+1) → E} {u : Fin (n+1) → Fin (n+1) → ℝ}
    {c T : ℝ}

theorem count_conjugate (h : ReducedFrame v w u) (hc : 0 ≤ c) (hT : 1 ≤ T)
    (s : Finset (Matrix (Fin (n+1)) (Fin (n+1)) ℤ))
    (hs : ∀ B ∈ s, frob ((diagonal (fun i => ‖w i‖) * Matrix.of u) *
      B.map (Int.cast : ℤ → ℝ) * (diagonal (fun i => ‖w i‖) * Matrix.of u)⁻¹) ≤ c*T) :
    (∏ i, ∏ j with i < j, ‖w i‖ / ‖w j‖) * (s.card : ℝ) ≤
      blockConstant (n+1) (2^n) c * T^((n+1)^2) *
      ∏ i : Fin n, max T⁻¹ (exp (-((gapCoordinates n (fun j => log ‖w j‖)).2 i))) := by
  obtain ⟨V,_,hi,_⟩ := unit_triangular_inverse (U := Matrix.of u) h.diag h.lower
  have he : (diagonal (fun i => ‖w i‖) * Matrix.of u)⁻¹ =
      V * diagonal (fun i => ‖w i‖⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (Matrix.of u), hi, Matrix.mul_one,
      diagonal_mul_diagonal]
    simp [h.nz]
  simp only [he] at hs
  exact h.count_block hc hT hi s hs

theorem diagonal_finite (h : ReducedFrame v w u) (hc : 0 ≤ c) (hT : 1 ≤ T) :
    {B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ | frob ((diagonal (fun i => ‖w i‖) * Matrix.of u) *
      B.map (Int.cast : ℤ → ℝ) * (diagonal (fun i => ‖w i‖) * Matrix.of u)⁻¹) ≤ c*T}.Finite := by
  have hp (i) := norm_pos_iff.mpr (h.nz i)
  exact finite_of_weighted_count (Finset.prod_pos fun i _ =>
    Finset.prod_pos fun j _ => div_pos (hp i) (hp j))
    (fun s hs => h.count_conjugate hc hT s (fun _ hB => hs hB))

theorem diagonal_tsum (h : ReducedFrame v w u) (hc : 0 ≤ c) (hT : 1 ≤ T) :
    ENNReal.ofReal (∏ i, ∏ j with i < j, ‖w i‖ / ‖w j‖) *
      (∑' B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ, frobIndicator (c*T)
        ((diagonal (fun i => ‖w i‖) * Matrix.of u) * B.map (Int.cast : ℤ → ℝ) *
          (diagonal (fun i => ‖w i‖) * Matrix.of u)⁻¹)) ≤
      ENNReal.ofReal (blockConstant (n+1) (2^n) c * T^((n+1)^2) *
        ∏ i : Fin n, max T⁻¹ (exp (-((gapCoordinates n (fun j => log ‖w j‖)).2 i)))) := by
  classical
  let s := (h.diagonal_finite hc hT).toFinset
  have hs := h.count_conjugate hc hT s (fun _ hB => by simpa only [s, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hB)
  have hn := Finset.prod_nonneg (s := Finset.univ) fun i _ =>
    Finset.prod_nonneg (s := Finset.univ.filter (i < ·)) fun j _ =>
      div_nonneg (norm_nonneg (w i)) (norm_nonneg (w j))
  have he := ENNReal.ofReal_le_ofReal hs
  rw [ENNReal.ofReal_mul hn, ENNReal.ofReal_natCast] at he
  rw [tsum_eq_sum (s := s)]
  · convert he using 2
    refine (Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞)) ?_).trans (by simp)
    intro B hB
    simp only [s, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hB
    simp [frobIndicator, Set.indicator, hB]
  · intro B hB
    simp only [s, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hB
    simp [frobIndicator, Set.indicator, hB]

end ReducedFrame
end Matrices
