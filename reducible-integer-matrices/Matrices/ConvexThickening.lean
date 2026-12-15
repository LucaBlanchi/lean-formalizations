module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

@[expose] public section


open Metric Set
open scoped Pointwise

namespace Matrices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {r δ T : ℝ}

/-- The radius-δ cell errors can be absorbed in a dilate of the inball. -/
theorem closedBall_subset_dilate (hball : closedBall (0 : E) r ⊆ K) (hr : 0 < r)
    (hδ : 0 ≤ δ) : closedBall (0 : E) δ ⊆ (δ / r) • K := by
  have h := Set.smul_set_mono (a := δ / r) hball
  rwa [smul_closedBall _ _ hr.le, smul_zero, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hδ hr.le), div_mul_cancel₀ _ hr.ne'] at h

/-- Adding the cell radius at an arbitrary nonnegative scale. -/
theorem scaled_outer_thickening (hK : Convex ℝ K) (hball : closedBall (0 : E) r ⊆ K)
    (hr : 0 < r) (hδ : 0 ≤ δ) (hT : 0 ≤ T) :
    T • K + closedBall (0 : E) δ ⊆ (T + δ/r) • K := by
  rw [hK.add_smul hT (div_nonneg hδ hr.le)]
  exact Set.add_subset_add Subset.rfl (closedBall_subset_dilate hball hr hδ)

theorem scaled_inner_thickening (hK : Convex ℝ K) (hball : closedBall (0 : E) r ⊆ K)
    (hr : 0 < r) (hδ : 0 ≤ δ) (hT : δ/r ≤ T) :
    (T - δ/r) • K + closedBall (0 : E) δ ⊆ T • K := by
  simpa only [sub_add_cancel] using scaled_outer_thickening hK hball hr hδ (sub_nonneg.mpr hT)

theorem convex_thickening (hK : Convex ℝ K) (hball : closedBall (0 : E) r ⊆ K)
    (hr : 0 < r) (hδ : 0 ≤ δ) (hle : δ ≤ r) :
    (K + closedBall (0 : E) δ ⊆ (1 + δ/r) • K) ∧
    ((1 - δ/r) • K + closedBall (0 : E) δ ⊆ K) := by
  constructor
  · simpa only [one_smul] using scaled_outer_thickening hK hball hr hδ zero_le_one
  · simpa only [one_smul] using scaled_inner_thickening hK hball hr hδ
      ((div_le_one hr).mpr hle)

end Matrices
