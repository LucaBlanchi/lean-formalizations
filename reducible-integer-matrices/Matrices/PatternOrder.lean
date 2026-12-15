module

public import Matrices.FlagPatternUpper
public import Matrices.PatternLower
public import Mathlib.Analysis.Asymptotics.Theta

@[expose] public section


namespace Matrices
open Filter Real

/-- The order-of-growth assertion of Theorem 2, for irreducible or arbitrary coprime factors. -/
theorem pattern_count_isTheta (n : ℕ) {r : ℕ} (hr : 2 ≤ r) (k : Fin r → ℕ)
    (hk : ∀ i, 1 ≤ k i) (hs : (∑ i,k i)=n) (b : Body) (irr : Bool) :
    (fun T => (patternCount n k b T irr : ℝ)) =Θ[atTop]
      (fun T : ℝ => T^(n^2-crossDegree k)*(log T)^(r-1)) := by
  obtain ⟨C,hC,hupper⟩ := patternUpper n b hr k hk hs
  obtain ⟨D,hD,hlower⟩ := pattern_lower n b (by omega) k hk hs
  have htop (T) : patternCount n k b T irr ≤ patternCount n k b T false := by
    cases irr
    · exact le_rfl
    · exact irreducible_pattern_le n k b T
  have hbot (T) : patternCount n k b T true ≤ patternCount n k b T irr := by
    cases irr
    · exact irreducible_pattern_le n k b T
    · exact le_rfl
  constructor
  · apply Asymptotics.isBigO_iff.mpr
    refine ⟨C,?_⟩
    filter_upwards [hupper,eventually_ge_atTop (2:ℝ)] with T ht hT
    have hl := log_nonneg (show 1 ≤ T by linarith)
    have hp : 0 ≤ T := by linarith
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (by positivity),← mul_assoc]
    exact (Nat.cast_le (α := ℝ) |>.mpr (htop T)).trans ht
  · apply Asymptotics.isBigO_iff.mpr
    refine ⟨D,?_⟩
    filter_upwards [hlower,eventually_ge_atTop (2:ℝ)] with T ht hT
    have hl := log_nonneg (show 1 ≤ T by linarith)
    have hp : 0 ≤ T := by linarith
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact ht.trans (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (hbot T)) hD.le)

end Matrices
