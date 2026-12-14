module

public import AiMath.QuantumTailContinuity

@[expose] public section

namespace AiMath.Quantum
open Filter Topology

/-- The actual fair-binomial tail has the Bernoulli relative-entropy rate
for every sequence of integer query budgets with limiting fraction in (1/2,1). -/
theorem binomialTail_large_deviation (q : ℕ → ℕ) {s : ℝ}
    (hs : 1/2<s) (hs1 : s<1)
    (hq : Tendsto (fun n => (q n:ℝ)/(n:ℝ)) atTop (𝓝 s)) :
    Tendsto (fun n => Real.log (binomialTail n (q n))/(n:ℝ)) atTop (𝓝 (-binomialRate s)) := by
  have hs0 : 0<s := by linarith
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp := tiltedParameter_tendsto q hq
  have hIp := (continuousAt_binomialRate hs0 hs1).tendsto.comp hp
  have hOp := (continuousAt_binomialLogOdds hs0 hs1).tendsto.comp hp
  have hIq := (continuousAt_binomialRate hs0 hs1).tendsto.comp hq
  let lo := fun n : ℕ => Real.log (3/4:ℝ)/(n:ℝ)-binomialRate (tiltedParameter n (q n))-
    (Real.sqrt (n:ℝ)/(n:ℝ))*Real.log (tiltedParameter n (q n)/(1-tiltedParameter n (q n)))
  let hi := fun n : ℕ => -binomialRate ((q n:ℝ)/(n:ℝ))
  have hlo : Tendsto lo atTop (𝓝 (-binomialRate s)) := by
    have hc : Tendsto (fun n : ℕ => Real.log (3/4:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hN
    simpa only [lo, Function.comp_apply, zero_sub, zero_mul, sub_zero] using
      (hc.sub hIp).sub (sqrt_div_nat_tendsto.mul hOp)
  have hhi : Tendsto hi atTop (𝓝 (-binomialRate s)) := hIq.neg
  have hqlo : ∀ᶠ n in atTop, (1/2:ℝ)<(q n:ℝ)/(n:ℝ) := (tendsto_order.mp hq).1 _ hs
  have hqhi : ∀ᶠ n in atTop, (q n:ℝ)/(n:ℝ)<1 := (tendsto_order.mp hq).2 _ hs1
  have hphi : ∀ᶠ n in atTop, tiltedParameter n (q n)<1 := (tendsto_order.mp hp).2 _ hs1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [eventually_ge_atTop (1:ℕ), hqlo, hphi] with n hn hql hpl
    have hn0 : 0<n := by omega
    have hnP : (0:ℝ)<n := by exact_mod_cast hn0
    have hqn : (n:ℝ)/2≤q n := by
      have hh := (lt_div_iff₀ hnP).mp hql
      linarith
    have h := div_le_div_of_nonneg_right (binomialTail_log_lower hn0 hqn hpl) hnP.le
    have he : lo n = (Real.log (3/4:ℝ)-(n:ℝ)*binomialRate (tiltedParameter n (q n))-
      Real.sqrt n*Real.log (tiltedParameter n (q n)/(1-tiltedParameter n (q n))))/(n:ℝ) := by
      dsimp [lo]
      field_simp <;> ring
    rw [he]
    exact h
  · filter_upwards [eventually_ge_atTop (1:ℕ), hqlo, hqhi] with n hn hql hqh
    have hn0 : 0<n := by omega
    have hnP : (0:ℝ)<n := by exact_mod_cast hn0
    have hqn : (n:ℝ)/2≤q n := by
      have hh := (lt_div_iff₀ hnP).mp hql
      linarith
    have hlt : q n<n := by
      have hh := (div_lt_iff₀ hnP).mp hqh
      have hh' : (q n:ℝ)<(n:ℝ) := by linarith
      exact_mod_cast hh'
    calc
      _ ≤ (-(n:ℝ)*binomialRate ((q n:ℝ)/(n:ℝ)))/(n:ℝ) :=
        div_le_div_of_nonneg_right (binomialTail_log_upper hn0 hqn hlt) hnP.le
      _ = hi n := by dsimp [hi]; field_simp

#print axioms binomialTail_large_deviation
end AiMath.Quantum
