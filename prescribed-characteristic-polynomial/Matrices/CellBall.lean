module

public import Matrices.CellSandwich
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Analysis.Convex.Basic

@[expose] public section


namespace Matrices
open Module Submodule MeasureTheory Metric
open scoped Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (x : E) (μ : Measure E) [μ.IsAddHaarMeasure] {q T : ℝ}

theorem latticeCellRadius_nonneg : 0 ≤ latticeCellRadius L := by
  obtain ⟨S,_,hs,hb⟩ := exists_cell_radius L
  obtain ⟨z,hz,_⟩ := hs 0
  exact (norm_nonneg _).trans (hb _ hz)

/-- Effective ball estimate for one coset. The inner bound also holds when
the shrunken radius is negative, in which case the ball is empty. -/
theorem cosetRegion_ball (hq : 0 < q) (T : ℝ) :
    μ.real (closedBall 0 (T-q*latticeCellRadius L)) ≤
      (cosetRegion L x q (closedBall 0 T)).ncard * (q ^ finrank ℝ E * ZLattice.covolume L μ) ∧
    (cosetRegion L x q (closedBall 0 T)).ncard * (q ^ finrank ℝ E * ZLattice.covolume L μ) ≤
      μ.real (closedBall 0 (T+q*latticeCellRadius L)) := by
  apply cosetRegion_sandwich L x μ hq isBounded_closedBall isBounded_closedBall
  · intro z hz y hy
    rw [mem_closedBall, dist_zero_right] at hz ⊢
    linarith [norm_le_norm_sub_add y z, norm_sub_rev z y]
  · intro y hy z hz
    rw [mem_closedBall, dist_zero_right] at hy ⊢
    linarith [norm_le_norm_sub_add z y]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem convex_expand_mem {K : Set E} (hc : Convex ℝ K) (hi : closedBall 0 1 ⊆ K)
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) {y z : E} (hy : y ∈ r • K) (hz : ‖z-y‖ ≤ t) :
    z ∈ (r+t) • K := by
  rw [hc.add_smul hr ht]
  have h : z-y ∈ t • closedBall (0:E) 1 := by
    rw [_root_.smul_closedBall _ _ zero_le_one, smul_zero, Real.norm_eq_abs, abs_of_nonneg ht,
      mul_one, mem_closedBall, dist_zero_right]
    exact hz
  exact ⟨y,hy,z-y,Set.smul_set_mono hi h,add_sub_cancel _ _⟩

theorem cosetRegion_convex {K : Set E} (hk : Bornology.IsBounded K) (hc : Convex ℝ K)
    (hi : closedBall 0 1 ⊆ K) (hq : 0 < q) (ht : q*latticeCellRadius L ≤ T) :
    (T-q*latticeCellRadius L)^finrank ℝ E * μ.real K ≤
      (cosetRegion L x q (T • K)).ncard * (q ^ finrank ℝ E * ZLattice.covolume L μ) ∧
    (cosetRegion L x q (T • K)).ncard * (q ^ finrank ℝ E * ZLattice.covolume L μ) ≤
      (T+q*latticeCellRadius L)^finrank ℝ E * μ.real K := by
  have hp := mul_nonneg hq.le (latticeCellRadius_nonneg L)
  have he {t : ℝ} (h : 0 ≤ t) : μ.real (t • K) = t^finrank ℝ E * μ.real K := by
    rw [measureReal_def, Measure.addHaar_smul_of_nonneg μ h, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg h _), measureReal_def]
  rw [← he (sub_nonneg.mpr ht), ← he (add_nonneg (hp.trans ht) hp)]
  apply cosetRegion_sandwich L x μ hq (hk.smul₀ _) (hk.smul₀ _)
  · intro z hz y hy
    rw [norm_sub_rev] at hy
    simpa only [sub_add_cancel] using convex_expand_mem hc hi (sub_nonneg.mpr ht) hp hz hy
  · intro y hy z hz
    exact convex_expand_mem hc hi (hp.trans ht) hp hy hz

end Matrices
