module

public import AiMath.QuantumTailModerateConditions

@[expose] public section

namespace AiMath.Quantum
open Filter Topology

/-- The fair-binomial moderate-deviation rate at every regular integer query
budget. The hypotheses express the budget scale, not a tail asymptotic. -/
theorem binomialTail_moderate_deviation (q : ℕ → ℕ) (L : ℕ → ℝ) {b : ℝ} (hb : 0<b)
    (hL : Tendsto L atTop atTop)
    (hL0 : Tendsto (fun n : ℕ => L n/(n:ℝ)) atTop (𝓝 0))
    (hz : Tendsto (fun n : ℕ => ((q n:ℝ)-(n:ℝ)/2)/Real.sqrt ((n:ℝ)*L n)) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => Real.log (binomialTail n (q n))/L n) atTop (𝓝 (-2*b^2)) := by
  have hIq := moderate_query_rate_tendsto q L hL hL0 hz
  have hIp := moderate_tilt_rate_tendsto q L hL hL0 hz
  have hO := moderate_log_odds_correction_tendsto q L hb hL hL0 hz
  have hc : Tendsto (fun n : ℕ => Real.log (3/4:ℝ)/L n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hL
  let lo := fun n : ℕ => Real.log (3/4:ℝ)/L n-
    (n:ℝ)*binomialRate (tiltedParameter n (q n))/L n-
      (Real.sqrt (n:ℝ)/L n)*Real.log (tiltedParameter n (q n)/(1-tiltedParameter n (q n)))
  let hi := fun n : ℕ => -(n:ℝ)*binomialRate ((q n:ℝ)/(n:ℝ))/L n
  have hlo : Tendsto lo atTop (𝓝 (-2*b^2)) := by
    simpa only [lo, zero_sub, sub_zero, neg_mul] using (hc.sub hIp).sub hO
  have hhi : Tendsto hi atTop (𝓝 (-2*b^2)) := by
    simpa only [hi, neg_div, neg_mul] using hIq.neg
  have hreg := moderate_eventual_regularity q L hb hL hL0 hz
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [hreg] with n hn
    obtain ⟨hn0,hLn,hqlo,hqlt,hp0,hp1⟩ := hn
    have hpLt : tiltedParameter n (q n)<1 := by linarith
    have h := div_le_div_of_nonneg_right (binomialTail_log_lower hn0 hqlo hpLt) hLn.le
    have he : lo n = (Real.log (3/4:ℝ)-(n:ℝ)*binomialRate (tiltedParameter n (q n))-
      Real.sqrt n*Real.log (tiltedParameter n (q n)/(1-tiltedParameter n (q n))))/L n := by
      dsimp [lo]
      field_simp <;> ring
    rw [he]
    exact h
  · filter_upwards [hreg] with n hn
    obtain ⟨hn0,hLn,hqlo,hqlt,hp0,hp1⟩ := hn
    exact div_le_div_of_nonneg_right (binomialTail_log_upper hn0 hqlo hqlt) hLn.le

#print axioms binomialTail_moderate_deviation
end AiMath.Quantum
