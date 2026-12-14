module

public import AiMath.QuantumTailLikelihood

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators Classical

/-- Exact tail sum on the word sample space, written with fair point masses. -/
theorem binomialTail_eq_indicator_sum (n q : ℕ) :
    binomialTail n q = ∑ w : Fin n → Bool,
      if q<OdlyzkoPoonen.trueBitCount w then 1/(2:ℝ)^n else 0 := by
  unfold binomialTail
  rw [OdlyzkoPoonen.uniformProbability_eq_average_indicator]
  unfold OdlyzkoPoonen.uniformAverage
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro w _
  split_ifs <;> simp

theorem fairWordWeight_tilt_upper {n : ℕ} {p : ℝ} (hp : 1/2≤p) (hp1 : p<1)
    (w : Fin n → Bool) (hw : (n:ℝ)*p≤realBitCount w) :
    1/(2:ℝ)^n ≤ Real.exp (-(n:ℝ)*binomialRate p)*biasedWordWeight p w := by
  have hp0 : 0<p := by linarith
  have h1p : 0<1-p := by linarith
  have hodds : 0≤Real.log (p/(1-p)) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ h1p).mpr
    linarith
  rw [fairWordWeight_tilt_identity hp0 hp1]
  apply mul_le_mul_of_nonneg_right _ (biasedWordWeight_nonneg hp0.le hp1.le w)
  apply Real.exp_le_exp.mpr
  have hm := mul_nonneg (sub_nonneg.mpr hw) hodds
  linarith

/-- Chernoff's upper bound derived from the exact per-word likelihood ratio. -/
theorem binomialTail_chernoff_parameter {n q : ℕ} {p : ℝ}
    (hp : 1/2≤p) (hp1 : p<1) (hq : (n:ℝ)*p≤q) :
    binomialTail n q ≤ Real.exp (-(n:ℝ)*binomialRate p) := by
  have hp0 : 0≤p := by linarith
  rw [binomialTail_eq_indicator_sum]
  calc
    _ ≤ ∑ w : Fin n → Bool, Real.exp (-(n:ℝ)*binomialRate p)*biasedWordWeight p w := by
      apply Finset.sum_le_sum
      intro w _
      by_cases hw : q<OdlyzkoPoonen.trueBitCount w
      · rw [if_pos hw]
        apply fairWordWeight_tilt_upper hp hp1
        rw [realBitCount_eq_trueBitCount]
        have hwR : (q:ℝ)<(OdlyzkoPoonen.trueBitCount w:ℝ) := by exact_mod_cast hw
        linarith
      · rw [if_neg hw]
        exact mul_nonneg (Real.exp_pos _).le (biasedWordWeight_nonneg hp0 hp1.le w)
    _ = _ := by
      rw [← Finset.mul_sum]
      have hm : (∑ w : Fin n → Bool, biasedWordWeight p w)=1 := by
        simpa [biasedMean] using biasedMean_one n p
      rw [hm, mul_one]

theorem binomialTail_chernoff {n q : ℕ} (hn : 0<n) (hq : (n:ℝ)/2≤q) (hqn : q<n) :
    binomialTail n q ≤ Real.exp (-(n:ℝ)*binomialRate ((q:ℝ)/(n:ℝ))) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  apply binomialTail_chernoff_parameter
  · apply (le_div_iff₀ hnR).mpr
    linarith
  · apply (div_lt_iff₀ hnR).mpr
    have hh : (q:ℝ)<(n:ℝ) := by exact_mod_cast hqn
    linarith
  · apply le_of_eq
    field_simp

#print axioms binomialTail_chernoff
end AiMath.Quantum
