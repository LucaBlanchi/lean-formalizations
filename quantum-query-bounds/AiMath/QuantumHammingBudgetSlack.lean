module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

/-- The negative walk-time term absorbs both preparation and cleanup costs.
The parameter s will be n^(1/3), so this bound preserves the leading n/2. -/
theorem joint_overhead_slack {s D a b : ℝ} (hs : 0<s) (hD : 0≤D) (ha : 0≤a) :
    -D^2/(4*s^3)+a*Real.sqrt D+b*D/s ≤ ((b+a/2)^2+a/2)*s := by
  have hcore (u : ℝ) : -u^4/4+a*u+b*u^2 ≤ (b+a/2)^2+a/2 := by
    have hl := mul_nonneg ha (sq_nonneg (u-1))
    have hq := sq_nonneg (u^2-2*(b+a/2))
    nlinarith
  have hm := mul_le_mul_of_nonneg_right (hcore (Real.sqrt D/s)) hs.le
  have hsq := Real.sq_sqrt hD
  generalize Real.sqrt D=y at *
  rw [← hsq]
  convert hm using 1 <;> field_simp [hs.ne'] <;> ring

#print axioms joint_overhead_slack
end
end AiMath.Quantum.Hamming
