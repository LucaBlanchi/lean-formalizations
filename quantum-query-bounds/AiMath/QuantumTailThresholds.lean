module

public import AiMath.QuantumTailBudgets

@[expose] public section

namespace AiMath.Quantum
open Filter Topology

/-- The least feasible integer budget for an error profile. Feasibility is
proved separately wherever this definition is used. -/
noncomputable def errorProfileThreshold (e : ℕ → ℕ → ℝ) (n : ℕ) (ε : ℝ) : ℕ :=
  sInf {q : ℕ | e n q≤ε}

theorem errorProfileThreshold_le (e : ℕ → ℕ → ℝ) (n q : ℕ) (ε : ℝ)
    (hq : e n q≤ε) : errorProfileThreshold e n ε≤q := by
  exact Nat.sInf_le hq

theorem lt_errorProfileThreshold (e : ℕ → ℕ → ℝ) (n q : ℕ) (ε : ℝ)
    (hne : {r : ℕ | e n r≤ε}.Nonempty) (hanti : Antitone (e n)) (hq : ε<e n q) :
    q<errorProfileThreshold e n ε := by
  have hpass : e n (errorProfileThreshold e n ε)≤ε := Nat.sInf_mem hne
  by_contra h
  have hle : errorProfileThreshold e n ε≤q := by omega
  have hh := (hanti hle).trans hpass
  linarith

/-- Constants multiplying an error power do not change its logarithmic rate. -/
theorem power_log_ratio_tendsto (g L : ℕ → ℝ) {r c : ℝ} (hc : 0<c) (p : ℕ)
    (hL : Tendsto L atTop atTop) (hg : ∀ᶠ n in atTop, 0<g n)
    (hlog : Tendsto (fun n : ℕ => Real.log (g n)/L n) atTop (𝓝 (-r))) :
    Tendsto (fun n : ℕ => Real.log (c*g n^p)/L n) atTop (𝓝 (-(p:ℝ)*r)) := by
  have hcL : Tendsto (fun n : ℕ => Real.log c/L n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hL
  have hh : Tendsto (fun n : ℕ => Real.log c/L n+(p:ℝ)*(Real.log (g n)/L n)) atTop
      (𝓝 (-(p:ℝ)*r)) := by
    simpa only [zero_add, mul_neg, neg_mul] using hcL.add (hlog.const_mul (p:ℝ))
  apply hh.congr'
  filter_upwards [hg] with n hgn
  rw [Real.log_mul hc.ne' (pow_ne_zero _ hgn.ne'), Real.log_pow]
  ring

theorem power_eventually_lt_exp_neg (g L : ℕ → ℝ) {r c : ℝ} (hc : 0<c) (p : ℕ)
    (hL : Tendsto L atTop atTop) (hg : ∀ᶠ n in atTop, 0<g n)
    (hlog : Tendsto (fun n : ℕ => Real.log (g n)/L n) atTop (𝓝 (-r)))
    (hr : 1<(p:ℝ)*r) : ∀ᶠ n in atTop, c*g n^p<Real.exp (-L n) := by
  have h := power_log_ratio_tendsto g L hc p hL hg hlog
  have he : ∀ᶠ n in atTop, Real.log (c*g n^p)/L n< -1 :=
    (tendsto_order.mp h).2 _ (by linarith)
  filter_upwards [he,hg,hL.eventually_gt_atTop 0] with n hn hgn hLn
  apply (Real.log_lt_iff_lt_exp (mul_pos hc (pow_pos hgn _))).mp
  have hh := (div_lt_iff₀ hLn).mp hn
  linarith

theorem exp_neg_eventually_lt_power (g L : ℕ → ℝ) {r c : ℝ} (hc : 0<c) (p : ℕ)
    (hL : Tendsto L atTop atTop) (hg : ∀ᶠ n in atTop, 0<g n)
    (hlog : Tendsto (fun n : ℕ => Real.log (g n)/L n) atTop (𝓝 (-r)))
    (hr : (p:ℝ)*r<1) : ∀ᶠ n in atTop, Real.exp (-L n)<c*g n^p := by
  have h := power_log_ratio_tendsto g L hc p hL hg hlog
  have he : ∀ᶠ n in atTop, -1<Real.log (c*g n^p)/L n :=
    (tendsto_order.mp h).1 _ (by linarith)
  filter_upwards [he,hg,hL.eventually_gt_atTop 0] with n hn hgn hLn
  apply (Real.lt_log_iff_exp_lt (mul_pos hc (pow_pos hgn _))).mp
  have hh := (lt_div_iff₀ hLn).mp hn
  linarith

/-- Conditional only on the stated finite pointwise error upper bounds.
The binomial rate at these integer budgets has already been proved. -/
theorem errorProfileThreshold_moderate_upper (e : ℕ → ℕ → ℝ) (L : ℕ → ℝ)
    {t C : ℝ} (ht : 0<t) (hC : 0<C) (p : ℕ)
    (hL : Tendsto L atTop atTop) (hL0 : Tendsto (fun n : ℕ => L n/(n:ℝ)) atTop (𝓝 0))
    (hE : ∀ᶠ n in atTop, e n (moderateBudget t L n)≤C*(binomialTail n (moderateBudget t L n))^p)
    (htp : 1<2*(p:ℝ)*t^2) :
    ∀ᶠ n in atTop, errorProfileThreshold e n (Real.exp (-L n))≤moderateBudget t L n := by
  have hz := moderateBudget_normalized_tendsto ht.le L hL
  have hreg := moderate_eventual_regularity (moderateBudget t L) L ht hL hL0 hz
  have hg : ∀ᶠ n in atTop, 0<binomialTail n (moderateBudget t L n) := by
    filter_upwards [hreg] with n hn
    exact binomialTail_pos hn.2.2.2.1
  have hlog := binomialTail_moderate_budget ht L hL hL0
  have hcmp := power_eventually_lt_exp_neg (fun n => binomialTail n (moderateBudget t L n)) L hC p hL hg
    (by simpa only [neg_mul] using hlog) (by nlinarith)
  filter_upwards [hE,hcmp] with n hEn hcmpn
  exact errorProfileThreshold_le e n _ _ (hEn.trans hcmpn.le)

theorem errorProfileThreshold_moderate_lower (e : ℕ → ℕ → ℝ) (L : ℕ → ℝ)
    {t c : ℝ} (ht : 0<t) (hc : 0<c) (p : ℕ)
    (hL : Tendsto L atTop atTop) (hL0 : Tendsto (fun n : ℕ => L n/(n:ℝ)) atTop (𝓝 0))
    (hanti : ∀ n, Antitone (e n)) (hfull : ∀ n, e n n≤0)
    (hE : ∀ᶠ n in atTop, c*(binomialTail n (moderateBudget t L n))^p≤e n (moderateBudget t L n))
    (htp : 2*(p:ℝ)*t^2<1) :
    ∀ᶠ n in atTop, moderateBudget t L n<errorProfileThreshold e n (Real.exp (-L n)) := by
  have hz := moderateBudget_normalized_tendsto ht.le L hL
  have hreg := moderate_eventual_regularity (moderateBudget t L) L ht hL hL0 hz
  have hg : ∀ᶠ n in atTop, 0<binomialTail n (moderateBudget t L n) := by
    filter_upwards [hreg] with n hn
    exact binomialTail_pos hn.2.2.2.1
  have hlog := binomialTail_moderate_budget ht L hL hL0
  have hcmp := exp_neg_eventually_lt_power (fun n => binomialTail n (moderateBudget t L n)) L hc p hL hg
    (by simpa only [neg_mul] using hlog) (by nlinarith)
  filter_upwards [hE,hcmp] with n hEn hcmpn
  have hne : {q : ℕ | e n q≤Real.exp (-L n)}.Nonempty :=
    ⟨n,(hfull n).trans (Real.exp_pos _).le⟩
  exact lt_errorProfileThreshold e n _ _ hne (hanti n) (hcmpn.trans_le hEn)

#print axioms errorProfileThreshold_moderate_upper
#print axioms errorProfileThreshold_moderate_lower
end AiMath.Quantum
