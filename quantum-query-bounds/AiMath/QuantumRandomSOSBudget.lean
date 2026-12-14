module

public import AiMath.QuantumQueryTheorem2Bounds
public import AiMath.QuantumTailBinomial

@[expose] public section

namespace AiMath.Quantum
open Filter Topology

/-- The budget used by the exact random sum-of-squares result. -/
noncomputable def randomSOSBudget (n : ℕ) : ℕ :=
  ⌈(n:ℝ)/2 + Real.sqrt ((n:ℝ)*Real.log (100*n)/2)⌉₊

/-- The printed budget puts the missing leverage score below 1/(100n). -/
theorem missingFraction_randomSOSBudget_le (n : ℕ) (hn : 0<n) :
    missingFraction n (randomSOSBudget n) ≤ 1/(100*n) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (100*n) := Real.log_nonneg (by linarith)
  have hs : 0 ≤ (n:ℝ)*Real.log (100*n)/2 := by positivity
  have hceil := Nat.le_ceil ((n:ℝ)/2 + Real.sqrt ((n:ℝ)*Real.log (100*n)/2))
  have hq : (n:ℝ)/2 ≤ randomSOSBudget n := by
    change (n:ℝ)/2 ≤ ⌈(n:ℝ)/2 + Real.sqrt ((n:ℝ)*Real.log (100*n)/2)⌉₊
    linarith [Real.sqrt_nonneg ((n:ℝ)*Real.log (100*n)/2)]
  rw [missingFraction_eq_binomialTail]
  apply (binomialTail_hoeffding hn hq).trans
  have hsq := Real.sq_sqrt hs
  have hshift : Real.sqrt ((n:ℝ)*Real.log (100*n)/2) ≤ (randomSOSBudget n:ℝ)-(n:ℝ)/2 := by
    change Real.sqrt _ ≤ (⌈(n:ℝ)/2 + Real.sqrt ((n:ℝ)*Real.log (100*n)/2)⌉₊:ℝ)-(n:ℝ)/2
    linarith
  have hpow := sq_le_sq₀ (Real.sqrt_nonneg ((n:ℝ)*Real.log (100*n)/2)) (by linarith : 0≤(randomSOSBudget n:ℝ)-(n:ℝ)/2)
  have he : -2*((randomSOSBudget n:ℝ)-(n:ℝ)/2)^2/n ≤ -Real.log (100*n) := by
    apply (div_le_iff₀ hnR).mpr
    nlinarith [hpow.mpr hshift]
  apply (Real.exp_le_exp.mpr he).trans_eq
  rw [Real.exp_neg,Real.exp_log (by positivity)]
  simp

#print axioms missingFraction_randomSOSBudget_le
end AiMath.Quantum
