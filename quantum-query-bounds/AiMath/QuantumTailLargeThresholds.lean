module

public import AiMath.QuantumTailThresholds

@[expose] public section

namespace AiMath.Quantum
open Filter Topology

theorem linearBudget_eventually_lt {s : ℝ} (hs : 0≤s) (hs1 : s<1) :
    ∀ᶠ n : ℕ in atTop, ⌊s*(n:ℝ)⌋₊<n := by
  have h := linearBudget_fraction_tendsto hs
  have hu : ∀ᶠ n : ℕ in atTop, (⌊s*(n:ℝ)⌋₊:ℝ)/(n:ℝ)<1 :=
    (tendsto_order.mp h).2 _ hs1
  filter_upwards [eventually_ge_atTop (1:ℕ),hu] with n hn hnu
  have hnP : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hh := (div_lt_iff₀ hnP).mp hnu
  have hh' : (⌊s*(n:ℝ)⌋₊:ℝ)<(n:ℝ) := by linarith
  exact_mod_cast hh'

/-- The supercritical large-deviation bracket. Its only error premise is an
actual finite pointwise upper bound along the tested integer budgets. -/
theorem errorProfileThreshold_linear_upper (e : ℕ → ℕ → ℝ) (L : ℕ → ℝ)
    {s C a : ℝ} (hs : 1/2<s) (hs1 : s<1) (hC : 0<C) (p : ℕ)
    (hL : Tendsto (fun n : ℕ => L n/(n:ℝ)) atTop (𝓝 a))
    (hE : ∀ᶠ n : ℕ in atTop, e n ⌊s*(n:ℝ)⌋₊≤C*(binomialTail n ⌊s*(n:ℝ)⌋₊)^p)
    (hsI : a<(p:ℝ)*binomialRate s) :
    ∀ᶠ n : ℕ in atTop, errorProfileThreshold e n (Real.exp (-L n))≤⌊s*(n:ℝ)⌋₊ := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hq := linearBudget_eventually_lt (show 0≤s by linarith) hs1
  have hg : ∀ᶠ n : ℕ in atTop, 0<binomialTail n ⌊s*(n:ℝ)⌋₊ := hq.mono (fun _ hn => binomialTail_pos hn)
  have hpow := power_log_ratio_tendsto (fun n : ℕ => binomialTail n ⌊s*(n:ℝ)⌋₊)
    (fun n : ℕ => (n:ℝ)) hC p hN hg (binomialTail_linear_budget hs hs1)
  have hsum := hpow.add hL
  have hcmp : ∀ᶠ n : ℕ in atTop,
      Real.log (C*(binomialTail n ⌊s*(n:ℝ)⌋₊)^p)/(n:ℝ)+L n/(n:ℝ)<0 :=
    (tendsto_order.mp hsum).2 _ (by linarith)
  filter_upwards [hcmp,hg,hE,eventually_ge_atTop (1:ℕ)] with n hn hgn hEn hn0
  have hnP : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have he : Real.log (C*(binomialTail n ⌊s*(n:ℝ)⌋₊)^p)/(n:ℝ)+L n/(n:ℝ)=
      (Real.log (C*(binomialTail n ⌊s*(n:ℝ)⌋₊)^p)+L n)/(n:ℝ) := by ring
  rw [he] at hn
  have hl := (div_lt_iff₀ hnP).mp hn
  have herror : C*(binomialTail n ⌊s*(n:ℝ)⌋₊)^p<Real.exp (-L n) := by
    apply (Real.log_lt_iff_lt_exp (mul_pos hC (pow_pos hgn _))).mp
    linarith
  exact errorProfileThreshold_le e n _ _ (hEn.trans herror.le)

/-- The subcritical large-deviation bracket, with feasibility supplied by full
recovery and monotonicity of the actual finite error profile. -/
theorem errorProfileThreshold_linear_lower (e : ℕ → ℕ → ℝ) (L : ℕ → ℝ)
    {s c a : ℝ} (hs : 1/2<s) (hs1 : s<1) (hc : 0<c) (p : ℕ)
    (hL : Tendsto (fun n : ℕ => L n/(n:ℝ)) atTop (𝓝 a))
    (hanti : ∀ n, Antitone (e n)) (hfull : ∀ n, e n n≤0)
    (hE : ∀ᶠ n : ℕ in atTop, c*(binomialTail n ⌊s*(n:ℝ)⌋₊)^p≤e n ⌊s*(n:ℝ)⌋₊)
    (hsI : (p:ℝ)*binomialRate s<a) :
    ∀ᶠ n : ℕ in atTop, ⌊s*(n:ℝ)⌋₊<errorProfileThreshold e n (Real.exp (-L n)) := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hq := linearBudget_eventually_lt (show 0≤s by linarith) hs1
  have hg : ∀ᶠ n : ℕ in atTop, 0<binomialTail n ⌊s*(n:ℝ)⌋₊ := hq.mono (fun _ hn => binomialTail_pos hn)
  have hpow := power_log_ratio_tendsto (fun n : ℕ => binomialTail n ⌊s*(n:ℝ)⌋₊)
    (fun n : ℕ => (n:ℝ)) hc p hN hg (binomialTail_linear_budget hs hs1)
  have hsum := hpow.add hL
  have hcmp : ∀ᶠ n : ℕ in atTop,
      0<Real.log (c*(binomialTail n ⌊s*(n:ℝ)⌋₊)^p)/(n:ℝ)+L n/(n:ℝ) :=
    (tendsto_order.mp hsum).1 _ (by linarith)
  filter_upwards [hcmp,hg,hE,eventually_ge_atTop (1:ℕ)] with n hn hgn hEn hn0
  have hnP : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have he : Real.log (c*(binomialTail n ⌊s*(n:ℝ)⌋₊)^p)/(n:ℝ)+L n/(n:ℝ)=
      (Real.log (c*(binomialTail n ⌊s*(n:ℝ)⌋₊)^p)+L n)/(n:ℝ) := by ring
  rw [he] at hn
  have hl := (lt_div_iff₀ hnP).mp hn
  have herror : Real.exp (-L n)<c*(binomialTail n ⌊s*(n:ℝ)⌋₊)^p := by
    apply (Real.lt_log_iff_exp_lt (mul_pos hc (pow_pos hgn _))).mp
    linarith
  have hne : {q : ℕ | e n q≤Real.exp (-L n)}.Nonempty :=
    ⟨n,(hfull n).trans (Real.exp_pos _).le⟩
  exact lt_errorProfileThreshold e n _ _ hne (hanti n) (herror.trans_le hEn)

#print axioms errorProfileThreshold_linear_upper
#print axioms errorProfileThreshold_linear_lower
end AiMath.Quantum
