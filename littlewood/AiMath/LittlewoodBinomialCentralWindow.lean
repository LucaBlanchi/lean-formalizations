module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic

@[expose] public section

namespace AiMath.Littlewood
open Filter
open scoped Classical Topology

/-- Scaling the manuscript's window t<=m^(9/16) by u=t/m. -/
theorem binomial_central_window_scaled {m u : ℝ} (hm : 0<m)
    (hu : |u|≤m^(9/16:ℝ)/m) :
    |u|≤m^(-(7/16:ℝ)) ∧ m*u^4≤m^(-(3/4:ℝ)) := by
  have he : m^(9/16:ℝ)/m=m^(-(7/16:ℝ)) := by
    rw [← Real.rpow_sub_one hm.ne']
    norm_num
  have hscaled : |u|≤m^(-(7/16:ℝ)) := hu.trans_eq he
  refine ⟨hscaled,?_⟩
  have hpow := pow_le_pow_left₀ (abs_nonneg u) hscaled 4
  have hu4 : |u|^4=u^4 := by
    simp only [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs]
  rw [hu4] at hpow
  calc
    _ ≤ m*(m^(-(7/16:ℝ)))^4 := mul_le_mul_of_nonneg_left hpow hm.le
    _ = m*m^(-(7/4:ℝ)) := by
      congr 1
      rw [← Real.rpow_natCast,← Real.rpow_mul hm.le]
      norm_num
    _ = _ := by
      nth_rewrite 1 [← Real.rpow_one m]
      rw [← Real.rpow_add hm]
      norm_num

/-- One degree threshold makes the finite relative-error hypotheses valid
for every point in the central window. The threshold is chosen before u. -/
theorem eventually_binomial_central_window_small :
    ∃ M₀ : ℕ,∀ m : ℕ,M₀≤m → ∀ u : ℝ,|u|≤(m:ℝ)^(9/16:ℝ)/(m:ℝ) →
      0<m ∧ |u|≤1/2 ∧ 4*(1/(m:ℝ)+(m:ℝ)*u^4)≤1 := by
  have hpow1 : Tendsto (fun m : ℕ => (m:ℝ)^(-(7/16:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<7/16)).comp tendsto_natCast_atTop_atTop
  have hpow3 : Tendsto (fun m : ℕ => (m:ℝ)^(-(3/4:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/4)).comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun m : ℕ => 1/(m:ℝ)) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hcost : Tendsto (fun m : ℕ => 4*(1/(m:ℝ)+(m:ℝ)^(-(3/4:ℝ)))) atTop (𝓝 (0:ℝ)) := by
    simpa using (hinv.add hpow3).const_mul 4
  have hev : ∀ᶠ m : ℕ in atTop,∀ u : ℝ,|u|≤(m:ℝ)^(9/16:ℝ)/(m:ℝ) →
      0<m ∧ |u|≤1/2 ∧ 4*(1/(m:ℝ)+(m:ℝ)*u^4)≤1 := by
    filter_upwards [hpow1.eventually_le_const (by norm_num : (0:ℝ)<1/2),
      hcost.eventually_le_const (by norm_num : (0:ℝ)<1),eventually_ge_atTop (1:ℕ)] with m h1 hc hm
    intro u hu
    have hmR : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
    obtain ⟨hscaled,hquartic⟩ := binomial_central_window_scaled hmR hu
    exact ⟨by omega,hscaled.trans h1,by nlinarith⟩
  exact eventually_atTop.mp hev

#print axioms eventually_binomial_central_window_small
end AiMath.Littlewood
