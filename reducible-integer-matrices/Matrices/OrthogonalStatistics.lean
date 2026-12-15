module

public import Matrices.OrthogonalMoment

@[expose] public section


namespace Matrices
open Real Finset
noncomputable section

/-- The two estimates of Lemma 7, with one constant depending only on the dimension. -/
theorem orthogonal_shell_estimates {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      (∀ s : ℝ, 1 ≤ s → ∀ V : Finset (Fin n → ℤ),
        (∀ v ∈ V, PrimitiveVector v ∧ R ≤ ‖euclideanIntVector v‖ ∧ ‖euclideanIntVector v‖ < 2*R ∧
          s*R^(((n-1:ℕ):ℝ)⁻¹) < orthogonalLastMinimum v) →
        (V.card:ℝ) ≤ C*R^n*s^(-orthogonalTailExponent n)) ∧
      (∀ V : Finset (Fin n → ℤ),
        (∀ v ∈ V, PrimitiveVector v ∧ R ≤ ‖euclideanIntVector v‖ ∧ ‖euclideanIntVector v‖ < 2*R) →
        ∑ v ∈ V,orthogonalLastMinimum v ≤ C*R^n*R^(((n-1:ℕ):ℝ)⁻¹)) := by
  let C := |orthogonalTailCost n| + |orthogonalMomentCost n| + 1
  have hC : 0 < C := by unfold C; positivity
  have ht : orthogonalTailCost n ≤ C := by
    have h := le_abs_self (orthogonalTailCost n)
    have hp := abs_nonneg (orthogonalMomentCost n)
    dsimp only [C]
    linarith
  have hm : orthogonalMomentCost n ≤ C := by
    have h := le_abs_self (orthogonalMomentCost n)
    have hp := abs_nonneg (orthogonalTailCost n)
    dsimp only [C]
    linarith
  refine ⟨C,hC,fun R hR => ⟨fun s hs V hv => ?_,fun V hv => ?_⟩⟩
  · have hR0 : 0 ≤ R := zero_le_one.trans hR
    have hs0 : 0 ≤ s := zero_le_one.trans hs
    have hb := orthogonal_tail_bound hn hR hs V (fun v h =>
      ⟨(hv v h).1,(hv v h).2.2.1.le,(hv v h).2.2.2.le⟩)
    have hp : 0 ≤ R^n * s^(-orthogonalTailExponent n) := by positivity
    have he := mul_le_mul_of_nonneg_right ht hp
    have hb' : (V.card:ℝ) ≤ orthogonalTailCost n*R^n*s^(-orthogonalTailExponent n) := by
      simpa only [orthogonalTailExponent,neg_div] using hb
    exact hb'.trans (by simpa only [mul_assoc] using he)
  · have hR0 : 0 ≤ R := zero_le_one.trans hR
    refine (orthogonal_moment_bound hn hR V (fun v h =>
      ⟨(hv v h).1,(hv v h).2.2.le⟩)).trans ?_
    have hp : 0 ≤ R^n * R^(((n-1:ℕ):ℝ)⁻¹) := by positivity
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hm hp

end
end Matrices
