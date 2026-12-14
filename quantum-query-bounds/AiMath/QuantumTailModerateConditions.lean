module

public import AiMath.QuantumTailModerateScaling

@[expose] public section

namespace AiMath.Quantum
open Filter Topology

theorem moderate_eventual_regularity (q : ℕ → ℕ) (L : ℕ → ℝ) {b : ℝ} (hb : 0<b)
    (hL : Tendsto L atTop atTop)
    (hL0 : Tendsto (fun n : ℕ => L n/(n:ℝ)) atTop (𝓝 0))
    (hz : Tendsto (fun n : ℕ => ((q n:ℝ)-(n:ℝ)/2)/Real.sqrt ((n:ℝ)*L n)) atTop (𝓝 b)) :
    ∀ᶠ n : ℕ in atTop, 0<n ∧ 0<L n ∧ (n:ℝ)/2≤q n ∧ q n<n ∧
      1/2≤tiltedParameter n (q n) ∧ tiltedParameter n (q n)≤3/4 := by
  have hfrac := moderate_query_fraction_tendsto q L hL hL0 hz
  have hp := tiltedParameter_tendsto q hfrac
  have hzpos : ∀ᶠ n : ℕ in atTop, 0<((q n:ℝ)-(n:ℝ)/2)/Real.sqrt ((n:ℝ)*L n) :=
    (tendsto_order.mp hz).1 _ hb
  have hqhi : ∀ᶠ n : ℕ in atTop, (q n:ℝ)/(n:ℝ)<1 :=
    (tendsto_order.mp hfrac).2 _ (by norm_num)
  have hphi : ∀ᶠ n : ℕ in atTop, tiltedParameter n (q n)<3/4 :=
    (tendsto_order.mp hp).2 _ (by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℕ),hL.eventually_gt_atTop 0,hzpos,hqhi,hphi]
    with n hn hLn hzn hqn hpn
  have hn0 : 0<n := by omega
  have hnR : (0:ℝ)<n := by exact_mod_cast hn0
  have hs : 0<Real.sqrt ((n:ℝ)*L n) := Real.sqrt_pos.mpr (mul_pos hnR hLn)
  have hzD : 0<(q n:ℝ)-(n:ℝ)/2 := by
    simpa only [zero_mul] using (lt_div_iff₀ hs).mp hzn
  have hqlo : (n:ℝ)/2≤q n := by linarith
  have hqlt : q n<n := by
    have hh := (div_lt_iff₀ hnR).mp hqn
    have hh' : (q n:ℝ)<(n:ℝ) := by linarith
    exact_mod_cast hh'
  exact ⟨hn0,hLn,hqlo,hqlt,tiltedParameter_ge_half hn0 hqlo,hpn.le⟩

/-- The extra square-root log-odds term in the tilted lower bound is o(L). -/
theorem moderate_log_odds_correction_tendsto (q : ℕ → ℕ) (L : ℕ → ℝ) {b : ℝ} (hb : 0<b)
    (hL : Tendsto L atTop atTop)
    (hL0 : Tendsto (fun n : ℕ => L n/(n:ℝ)) atTop (𝓝 0))
    (hz : Tendsto (fun n : ℕ => ((q n:ℝ)-(n:ℝ)/2)/Real.sqrt ((n:ℝ)*L n)) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => (Real.sqrt (n:ℝ)/L n)*
      Real.log (tiltedParameter n (q n)/(1-tiltedParameter n (q n)))) atTop (𝓝 0) := by
  have hC := moderate_tilt_center_tendsto q L hL hz
  have hI : Tendsto (fun n : ℕ => (Real.sqrt (L n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hL)
  have hU : Tendsto (fun n : ℕ => 8*(Real.sqrt ((n:ℝ)/L n)*(tiltedParameter n (q n)-1/2))*
      (Real.sqrt (L n))⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hC.const_mul 8).mul hI
  have hreg := moderate_eventual_regularity q L hb hL hL0 hz
  apply squeeze_zero' _ _ hU
  · filter_upwards [hreg] with n hn
    obtain ⟨hn0,hLn,hqlo,hqlt,hp0,hp1⟩ := hn
    have hden : 0<1-tiltedParameter n (q n) := by linarith
    have hlog : 0≤Real.log (tiltedParameter n (q n)/(1-tiltedParameter n (q n))) := by
      apply Real.log_nonneg
      apply (le_div_iff₀ hden).mpr
      linarith
    exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hLn.le) hlog
  · filter_upwards [hreg] with n hn
    obtain ⟨hn0,hLn,hqlo,hqlt,hp0,hp1⟩ := hn
    calc
      _ ≤ (Real.sqrt (n:ℝ)/L n)*(8*(tiltedParameter n (q n)-1/2)) :=
        mul_le_mul_of_nonneg_left (log_odds_le_linear hp0 hp1)
          (div_nonneg (Real.sqrt_nonneg _) hLn.le)
      _ = _ := by
        have hs := tilted_odds_correction_scaling (q:=q n) hn0 hLn
        nlinarith

#print axioms moderate_log_odds_correction_tendsto
end AiMath.Quantum
