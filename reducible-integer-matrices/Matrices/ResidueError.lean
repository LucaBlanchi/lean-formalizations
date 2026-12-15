module

public import Matrices.ResidueCells
public import Mathlib.Algebra.Order.Ring.Abs

@[expose] public section


namespace Matrices
open Module MeasureTheory Metric
open scoped Pointwise

private theorem cell_power_error (d : ℕ) {T R : ℝ} (hr : 0 ≤ R) (ht : R ≤ T)
    {x : ℝ} (h : |x-T| ≤ R) :
    |x^d-T^d| ≤ R * d * (2*T)^(d-1) := by
  have hp := hr.trans ht
  have hx : |x| ≤ 2*T := by rw [abs_le] at h ⊢; constructor <;> linarith
  have hm : max |x| |T| ≤ 2*T := max_le hx (by rw [abs_of_nonneg hp]; linarith)
  exact (abs_pow_sub_pow_le x T d).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
    (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hm _)
    (pow_nonneg (le_max_of_le_left (abs_nonneg _)) _) (by positivity))

theorem cell_error_of_sandwich (d : ℕ) {T R θ M V N : ℝ} (hr : 0 ≤ R) (ht : R ≤ T)
    (hθ : 0 ≤ θ) (hm : 0 ≤ M) (hv : 0 < V)
    (h : θ * (T-R)^d * M / V ≤ N ∧ N ≤ θ * (T+R)^d * M / V) :
    |N - θ * T^d * M / V| ≤ θ * (R * d * (2*T)^(d-1)) * M / V := by
  have hh (x : ℝ) (hx : |x-T| ≤ R) :
      |θ * x^d * M / V - θ * T^d * M / V| ≤ θ * (R * d * (2*T)^(d-1)) * M / V := by
    rw [← sub_div, ← sub_mul, ← mul_sub, abs_div, abs_mul, abs_mul,
      abs_of_nonneg hθ, abs_of_nonneg hm, abs_of_pos hv]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (cell_power_error d hr ht hx) hθ) hm) hv.le
  exact abs_le.mpr ⟨(abs_le.mp (hh (T-R) (by simp [abs_of_nonneg hr]))).1.trans
      (sub_le_sub h.1 le_rfl),
    (sub_le_sub h.2 le_rfl).trans (abs_le.mp (hh (T+R) (by simp [abs_of_nonneg hr]))).2⟩

theorem residueRegion_error {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (x : ι → E) (μ : Measure E) [μ.IsAddHaarMeasure] {K : Set E} {q T : ℝ}
    (hk : Bornology.IsBounded K) (hc : Convex ℝ K) (hi : closedBall 0 1 ⊆ K)
    (hq : 0 < q) (ht : q*latticeCellRadius L ≤ T) (hx : distinctResidues L x q) :
    let d := finrank ℝ E
    let θ := (Fintype.card ι : ℝ) / q ^ d
    |((residueRegion L x q (T • K)).ncard : ℝ) - θ * T^d * μ.real K / ZLattice.covolume L μ| ≤
      θ * (q * latticeCellRadius L * d * (2*T)^(d-1)) * μ.real K / ZLattice.covolume L μ := by
  exact cell_error_of_sandwich _ (mul_nonneg hq.le (latticeCellRadius_nonneg L)) ht
    (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hq.le _)) measureReal_nonneg
    (ZLattice.covolume_pos L μ) (residueRegion_convex L x μ hk hc hi hq ht hx)

end Matrices
