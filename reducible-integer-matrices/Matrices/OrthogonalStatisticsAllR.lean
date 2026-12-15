module

public import Matrices.OrthogonalStatistics

@[expose] public section


namespace Matrices
open Real Finset
noncomputable section

theorem orthogonal_shell_all_radii {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R →
      (∀ s : ℝ, 1 ≤ s → ∀ V : Finset (Fin n → ℤ),
        (∀ v ∈ V, PrimitiveVector v ∧ R ≤ ‖euclideanIntVector v‖ ∧ ‖euclideanIntVector v‖ < 2*R ∧
          s*R^(((n-1:ℕ):ℝ)⁻¹) < orthogonalLastMinimum v) →
        (V.card:ℝ) ≤ C*R^n*s^(-orthogonalTailExponent n)) ∧
      (∀ V : Finset (Fin n → ℤ),
        (∀ v ∈ V, PrimitiveVector v ∧ R ≤ ‖euclideanIntVector v‖ ∧ ‖euclideanIntVector v‖ < 2*R) →
        ∑ v ∈ V,orthogonalLastMinimum v ≤ C*R^n*R^(((n-1:ℕ):ℝ)⁻¹)) := by
  let a := orthogonalTailExponent n
  let d := ((n-1:ℕ):ℝ)⁻¹
  let U := (2:ℝ)^d
  let A := (|orthogonalTailCost n| + 5^n)*2^n*U^a
  let B := |orthogonalMomentCost n| *2^n*U
  have ha : 0 < a := zero_lt_one.trans (orthogonalTailExponent_gt_one hn)
  have hu : 0 < U := by unfold U; positivity
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨A+B,by positivity,?_⟩
  intro R hR
  by_cases hh : 1 ≤ 2*R
  · have hhh : 2*R ≤ 2*(2*R) := by linarith
    constructor
    · intro s hs V hv
      have hp := zero_lt_one.trans_le hs
      have he : (V.card:ℝ) ≤ (|orthogonalTailCost n|+5^n)*(2*R)^n*(s/U)^(-a) := by
        by_cases h : 1 ≤ s/U
        · have h0 := orthogonal_tail_bound hn hh h V (by
            intro v hm
            have hρ : s/U * (2*R)^d = s*R^d := by
              rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hR.le,← mul_assoc,div_mul_cancel₀ _ hu.ne']
            exact ⟨(hv v hm).1,(hv v hm).2.2.1.le.trans hhh,hρ.trans_le (hv v hm).2.2.2.le⟩)
          have h1 : (V.card:ℝ) ≤ orthogonalTailCost n*(2*R)^n*(s/U)^(-a) := by
            simpa only [a,orthogonalTailExponent,neg_div] using h0
          exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            ((le_abs_self _).trans (le_add_of_nonneg_right (by positivity))) (by positivity))
            (by positivity))
        · have hle : 1 ≤ (s/U)^(-a) := one_le_rpow_of_pos_of_le_one_of_nonpos
            (by positivity) (le_of_not_ge h) (by linarith)
          refine (int_vector_shell_card hh V
            (fun v hm => (hv v hm).2.2.1.le.trans hhh)).trans ?_
          rw [mul_pow]
          exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _))
            (by positivity)).trans (le_mul_of_one_le_right (by positivity) hle)
      refine he.trans ?_
      rw [mul_pow,div_rpow hp.le hu.le,rpow_neg hu.le,div_inv_eq_mul]
      change _ ≤ (A+B)*R^n*s^(-a)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB : A ≤ A+B)
          (pow_nonneg hR.le n)) (by positivity))
      unfold A
      ring
    · intro V hv
      refine (orthogonal_moment_bound hn hh V
        (fun v hm => ⟨(hv v hm).1,(hv v hm).2.2.le.trans hhh⟩)).trans ?_
      rw [mul_pow,mul_rpow (by norm_num : (0:ℝ) ≤ 2) hR.le]
      have h : orthogonalMomentCost n * 2^n * U ≤ A+B :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
          hu.le).trans (le_add_of_nonneg_left hA.le)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h (pow_nonneg hR.le n)) (rpow_nonneg hR.le d))
      unfold U d
      ring
  · have hempty {V : Finset (Fin n → ℤ)} (hv : ∀ v ∈ V,
        PrimitiveVector v ∧ ‖euclideanIntVector v‖ < 2*R) : V = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hm
      obtain ⟨hp,hv⟩ := hv v hm
      exact hh (((one_le_rationalHeight _).trans_eq hp.line_height).trans hv.le)
    constructor
    · intro s hs V hv
      have hs' := zero_lt_one.trans_le hs
      rw [hempty (V := V) (fun v h => ⟨(hv v h).1,(hv v h).2.2.1⟩),card_empty,Nat.cast_zero]
      positivity
    · intro V hv
      rw [hempty (V := V) (fun v h => ⟨(hv v h).1,(hv v h).2.2⟩),sum_empty]
      positivity

end
end Matrices
