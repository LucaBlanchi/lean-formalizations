module

public import AiMath.QuantumProbabilityChebyshev
public import AiMath.QuantumTailBinomial

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators Classical

/-- Relative entropy of Bernoulli(p) with respect to the fair bit. -/
noncomputable def binomialRate (p : ℝ) : ℝ :=
  p*Real.log (2*p)+(1-p)*Real.log (2*(1-p))

theorem realBitCount_eq_trueBitCount {n : ℕ} (w : Fin n → Bool) :
    realBitCount w = (OdlyzkoPoonen.trueBitCount w:ℝ) := by
  simp [realBitCount, OdlyzkoPoonen.trueBitCount]

/-- Exact product density, with no change-of-measure axiom. -/
theorem biasedWordWeight_exp {n : ℕ} {p : ℝ} (hp : 0<p) (hp1 : p<1)
    (w : Fin n → Bool) :
    biasedWordWeight p w = Real.exp (realBitCount w*Real.log p+
      ((n:ℝ)-realBitCount w)*Real.log (1-p)) := by
  have h1p : 0<1-p := by linarith
  have hb (b : Bool) : biasedBitWeight p b = Real.exp (
      (if b then (1:ℝ) else 0)*Real.log p+
      (1-(if b then (1:ℝ) else 0))*Real.log (1-p)) := by
    cases b <;> simp [biasedBitWeight, Real.exp_log hp, Real.exp_log h1p]
  unfold biasedWordWeight
  simp_rw [hb]
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    Finset.sum_sub_distrib]
  simp [realBitCount]

theorem binomialRate_expand {p : ℝ} (hp : 0<p) (hp1 : p<1) :
    binomialRate p = Real.log 2+p*Real.log p+(1-p)*Real.log (1-p) := by
  unfold binomialRate
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hp.ne',
    Real.log_mul (by norm_num : (2:ℝ)≠0) (by linarith : 1-p≠0)]
  ring

theorem fairWordWeight_exp (n : ℕ) :
    1/(2:ℝ)^n = Real.exp (-(n:ℝ)*Real.log 2) := by
  rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]
  simp [one_div]

/-- The fair-to-biased likelihood ratio evaluated on each actual word. -/
theorem fairWordWeight_tilt_identity {n : ℕ} {p : ℝ} (hp : 0<p) (hp1 : p<1)
    (w : Fin n → Bool) :
    1/(2:ℝ)^n = Real.exp (-(n:ℝ)*binomialRate p-
      (realBitCount w-(n:ℝ)*p)*Real.log (p/(1-p)))*biasedWordWeight p w := by
  rw [fairWordWeight_exp, biasedWordWeight_exp hp hp1, ← Real.exp_add]
  congr 1
  rw [binomialRate_expand hp hp1, Real.log_div hp.ne' (by linarith : 1-p≠0)]
  ring

theorem fairWordWeight_tilt_lower {n : ℕ} {p s : ℝ} (hp : 1/2≤p) (hp1 : p<1)
    (w : Fin n → Bool) (hw : |realBitCount w-(n:ℝ)*p|≤s) :
    Real.exp (-(n:ℝ)*binomialRate p-s*Real.log (p/(1-p)))*biasedWordWeight p w ≤
      1/(2:ℝ)^n := by
  have hp0 : 0<p := by linarith
  have h1p : 0<1-p := by linarith
  have hodds : 0≤Real.log (p/(1-p)) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ h1p).mpr
    linarith
  rw [fairWordWeight_tilt_identity hp0 hp1]
  apply mul_le_mul_of_nonneg_right _ (biasedWordWeight_nonneg hp0.le hp1.le w)
  apply Real.exp_le_exp.mpr
  have hz : realBitCount w-(n:ℝ)*p≤s := (le_abs_self _).trans hw
  nlinarith [mul_le_mul_of_nonneg_right hz hodds]

/-- The fair binomial upper tail dominates the tilted central interval.
The threshold condition ensures every word in that interval lies above q. -/
theorem binomialTail_tilt_lower {n q : ℕ} (hn : 0<n) {p : ℝ}
    (hp : 1/2≤p) (hp1 : p<1) (hq : (q:ℝ)+Real.sqrt n<(n:ℝ)*p) :
    (3/4)*Real.exp (-(n:ℝ)*binomialRate p-Real.sqrt n*Real.log (p/(1-p))) ≤
      binomialTail n q := by
  let c := Real.exp (-(n:ℝ)*binomialRate p-Real.sqrt n*Real.log (p/(1-p)))
  let G := fun w : Fin n → Bool => |realBitCount w-(n:ℝ)*p|≤Real.sqrt n
  have hp0 : 0≤p := by linarith
  have hc : 0≤c := (Real.exp_pos _).le
  have hmass := biased_count_central_mass hn hp0 hp1.le
  have hG (w : Fin n → Bool) (hw : G w) : q<OdlyzkoPoonen.trueBitCount w := by
    have hl := (neg_le_neg hw).trans (neg_abs_le (realBitCount w-(n:ℝ)*p))
    have he := realBitCount_eq_trueBitCount w
    have hreal : (q:ℝ)<(OdlyzkoPoonen.trueBitCount w:ℝ) := by linarith
    exact_mod_cast hreal
  calc
    _ ≤ biasedProbability p G*c := mul_le_mul_of_nonneg_right hmass hc
    _ = ∑ w : Fin n → Bool, if G w then c*biasedWordWeight p w else 0 := by
      unfold biasedProbability biasedMean
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : G w <;> simp [hw] <;> ring
    _ ≤ ∑ w : Fin n → Bool, if q<OdlyzkoPoonen.trueBitCount w then 1/(2:ℝ)^n else 0 := by
      apply Finset.sum_le_sum
      intro w _
      by_cases hw : G w
      · rw [if_pos hw, if_pos (hG w hw)]
        exact fairWordWeight_tilt_lower hp hp1 w hw
      · rw [if_neg hw]
        split_ifs <;> positivity
    _ = _ := by
      unfold binomialTail
      rw [OdlyzkoPoonen.uniformProbability_eq_average_indicator]
      unfold OdlyzkoPoonen.uniformAverage
      simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro w _
      split_ifs <;> simp

#print axioms fairWordWeight_tilt_lower
end AiMath.Quantum
