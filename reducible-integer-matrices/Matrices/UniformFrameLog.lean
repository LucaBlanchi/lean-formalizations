module

public import Matrices.ChangedSectionLog
public import Matrices.ChangedProjectedLog
public import Matrices.HeightLogBound
public import Matrices.LogAbsorption

@[expose] public section


namespace Matrices
open Real Submodule

/-- A common logarithmic window for the two frames, uniform in the ambient
change of coordinates and in the rational subspace. -/
theorem uniform_frame_log (k l a : ℕ) {C K : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {m : ℕ} (T : ℝ) (W : Submodule ℚ (Fin m → ℚ))
      (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
      2 ≤ T → rationalHeight W ≤ K * T^a →
      ‖e.toContinuousLinearMap‖ ≤ C → ‖e.symm.toContinuousLinearMap‖ ≤ C →
      (∀ {v w : Fin (k+1) → (euclideanSpan W).map e.toLinearMap}
         {u : Fin (k+1) → Fin (k+1) → ℝ}, ReducedFrame v w u → LinearIndependent ℝ v →
         span ℤ (Set.range v) = changedSection e W → ∀ i, |log ‖w i‖| ≤ B * log T) ∧
      (∀ {v w : Fin (l+1) → ((euclideanSpan W).map e.toLinearMap)ᗮ}
         {u : Fin (l+1) → Fin (l+1) → ℝ}, ReducedFrame v w u → LinearIndependent ℝ v →
         span ℤ (Set.range v) = changedProjectedLattice e W → ∀ i, |log ‖w i‖| ≤ B * log T) := by
  have hc := log_nonneg hC
  have hk := log_nonneg hK
  have h2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  obtain ⟨B₁, hb₁, h₁⟩ := exists_log_budget
    ((k+1 : ℝ) * log C + log K + (k+1 : ℝ) * (log C + k * log 2))
    a (by positivity) (by positivity)
  obtain ⟨B₂, _, h₂⟩ := exists_log_budget
    ((l+1 : ℝ) * log C + (l+1 : ℝ) * (log K + log C + l * log 2))
    ((l+1 : ℝ) * a) (by positivity) (by positivity)
  refine ⟨max B₁ B₂, hb₁.trans (le_max_left _ _), ?_⟩
  intro m T W e hT hW he hi
  have ht := log_nonneg (show 1 ≤ T by linarith)
  have hh := height_log_le W (by linarith : 0 < T) (zero_lt_one.trans_le hK) hW
  constructor
  · intro v w u h hv hs i
    refine (changed_section_log_window e W hC he hi h hv hs i).trans
      (le_trans ?_ ((h₁ T hT).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)))
    linarith only [hh]
  · intro v w u h hv hs i
    refine (changed_projected_log_window e W hC he hi h hv hs i).trans
      (le_trans ?_ ((h₂ T hT).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)))
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (l+1 : ℝ) by positivity)]

end Matrices
