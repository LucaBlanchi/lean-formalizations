module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section


open MeasureTheory Metric
open scoped ENNReal

namespace Matrices

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Submodule ℝ E} {z : E}

/-- A point of a perpendicular slice in the ambient ball lies in the
corresponding ball in the subspace. The centre also lies in the ambient ball. -/
theorem slice_mem (hz : ∀ u : P, inner ℝ z (u : E) = 0)
    {u : P} {L : ℝ} (hu : z + (u : E) ∈ closedBall (0 : E) L) :
    ‖z‖ ≤ L ∧ u ∈ closedBall (0 : P) L := by
  rw [mem_closedBall, dist_zero_right] at hu ⊢
  have he := norm_add_sq_real z (u : E)
  rw [hz u, mul_zero, add_zero] at he
  constructor
  · exact le_trans (le_of_sq_le_sq (he ▸ le_add_of_nonneg_right (sq_nonneg _))
      (norm_nonneg _)) hu
  · change ‖(u : E)‖ ≤ L
    exact le_trans (le_of_sq_le_sq (he ▸ le_add_of_nonneg_left (sq_nonneg _))
      (norm_nonneg _)) hu

/-- Lemma 3, geometric estimate for the translated section. -/
theorem slice_bound [MeasurableSpace P] (ν : Measure P)
    (hz : ∀ u : P, inner ℝ z (u : E) = 0) (L : ℝ) :
    (∫⁻ u : P, (closedBall (0 : E) L).indicator (fun _ => (1 : ℝ≥0∞)) (z + (u : E)) ∂ν)
      ≤ if ‖z‖ ≤ L then ν (closedBall (0 : P) L) else 0 := by
  split
  · refine le_trans (lintegral_mono ?_) (lintegral_indicator_one_le _)
    intro u
    dsimp only
    by_cases h : z + (u : E) ∈ closedBall (0 : E) L
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (slice_mem hz h).2]
      exact le_rfl
    · rw [Set.indicator_of_notMem h]
      exact bot_le
  · rename_i h
    have hu (u : P) : z + (u : E) ∉ closedBall (0 : E) L :=
      fun hm => h (slice_mem hz hm).1
    simp [Set.indicator_of_notMem, hu]

end Matrices
