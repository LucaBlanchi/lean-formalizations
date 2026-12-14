module

public import AiMath.QuantumTailLargeThresholds
public import AiMath.QuantumTailInverseRate

@[expose] public section

namespace AiMath.Quantum
open Filter Topology

noncomputable def linearProfileThreshold (e : ℕ → ℕ → ℝ) (L : ℕ → ℝ) (n : ℕ) : ℝ :=
  (errorProfileThreshold e n (Real.exp (-L n)):ℝ)/(n:ℝ)

theorem linearProfileThreshold_le_one (e : ℕ → ℕ → ℝ) (L : ℕ → ℝ)
    (hfull : ∀ n,e n n≤0) {n : ℕ} (hn : 0<n) : linearProfileThreshold e L n≤1 := by
  have hM : errorProfileThreshold e n (Real.exp (-L n))≤n :=
    Nat.sInf_le ((hfull n).trans (Real.exp_pos _).le)
  have hMR : (errorProfileThreshold e n (Real.exp (-L n)):ℝ)≤n := by exact_mod_cast hM
  exact (div_le_one (by exact_mod_cast hn : (0:ℝ)<n)).mpr hMR

theorem linearProfileThreshold_budget_le (e : ℕ → ℕ → ℝ) (L : ℕ → ℝ)
    {n q : ℕ} (hq : q≤errorProfileThreshold e n (Real.exp (-L n))) :
    (q:ℝ)/(n:ℝ)≤linearProfileThreshold e L n := by
  exact div_le_div_of_nonneg_right (by exact_mod_cast hq) (Nat.cast_nonneg _)

theorem linearProfileThreshold_le_budget (e : ℕ → ℕ → ℝ) (L : ℕ → ℝ)
    {n q : ℕ} (hq : errorProfileThreshold e n (Real.exp (-L n))≤q) :
    linearProfileThreshold e L n≤(q:ℝ)/(n:ℝ) := by
  exact div_le_div_of_nonneg_right (by exact_mod_cast hq) (Nat.cast_nonneg _)

/-- Integer linear-budget tests determine the full limit, including d=1
by exact full-query recovery. -/
theorem linearProfileThreshold_tendsto_of_brackets (e : ℕ → ℕ → ℝ) (L : ℕ → ℝ)
    {d : ℝ} (hd : 1/2<d) (hd1 : d≤1) (hfull : ∀ n,e n n≤0)
    (hlo : ∀ s : ℝ, 1/2<s → s<d → ∀ᶠ n : ℕ in atTop,
      ⌊s*(n:ℝ)⌋₊<errorProfileThreshold e n (Real.exp (-L n)))
    (hhi : ∀ s : ℝ, d<s → s<1 → ∀ᶠ n : ℕ in atTop,
      errorProfileThreshold e n (Real.exp (-L n))≤⌊s*(n:ℝ)⌋₊) :
    Tendsto (linearProfileThreshold e L) atTop (𝓝 d) := by
  apply tendsto_order.mpr
  constructor
  · intro a had
    obtain ⟨s,has,hsd⟩ := exists_between (max_lt had hd)
    have hs : 1/2<s := lt_of_le_of_lt (le_max_right _ _) has
    have has' : a<s := lt_of_le_of_lt (le_max_left _ _) has
    have hb := (tendsto_order.mp (linearBudget_fraction_tendsto (show 0≤s by linarith))).1 a has'
    filter_upwards [hlo s hs hsd,hb] with n hn hbn
    exact hbn.trans_le (linearProfileThreshold_budget_le e L hn.le)
  · intro a hda
    by_cases ha1 : 1<a
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
      exact (linearProfileThreshold_le_one e L hfull (by omega)).trans_lt ha1
    · have ha1' : a≤1 := le_of_not_gt ha1
      obtain ⟨s,hds,hsa⟩ := exists_between hda
      have hs : 0≤s := by linarith
      have hs1 : s<1 := hsa.trans_le ha1'
      have hb := (tendsto_order.mp (linearBudget_fraction_tendsto hs)).2 a hsa
      filter_upwards [hhi s hds hs1,hb] with n hn hbn
      exact (linearProfileThreshold_le_budget e L hn).trans_lt hbn

/-- Matching finite tail powers give the inverse-rate limit and its saturated
value at and above p log 2. -/
theorem linearPowerThreshold_tendsto (e : ℕ → ℕ → ℝ) (L : ℕ → ℝ)
    {a c C : ℝ} (ha : 0<a) (hc : 0<c) (hC : 0<C) (p : ℕ) (hp : 0<p)
    (hL : Tendsto (fun n : ℕ => L n/(n:ℝ)) atTop (𝓝 a))
    (hanti : ∀ n,Antitone (e n)) (hfull : ∀ n,e n n≤0)
    (hE : ∀ s : ℝ, 1/2<s → s<1 → ∀ᶠ n : ℕ in atTop,
      c*(binomialTail n ⌊s*(n:ℝ)⌋₊)^p≤e n ⌊s*(n:ℝ)⌋₊ ∧
      e n ⌊s*(n:ℝ)⌋₊≤C*(binomialTail n ⌊s*(n:ℝ)⌋₊)^p) :
    Tendsto (linearProfileThreshold e L) atTop (𝓝 (binomialRateInverse (a/p))) := by
  have hpR : (0:ℝ)<p := by exact_mod_cast hp
  have hap : 0<a/(p:ℝ) := div_pos ha hpR
  apply linearProfileThreshold_tendsto_of_brackets e L
    (binomialRateInverse_half_lt hap) (binomialRateInverse_bounds hap.le).2 hfull
  · intro s hs hsd
    have hs1 : s<1 := hsd.trans_le (binomialRateInverse_bounds hap.le).2
    have hI := (binomialRate_lt_iff_inverse hap hs hs1).mpr hsd
    have hpI : (p:ℝ)*binomialRate s<a := by
      have := (lt_div_iff₀ hpR).mp hI
      nlinarith
    exact errorProfileThreshold_linear_lower e L hs hs1 hc p hL hanti hfull
      ((hE s hs hs1).mono (fun _ hn=>hn.1)) hpI
  · intro s hds hs1
    have hs : 1/2<s := (binomialRateInverse_half_lt hap).trans hds
    have hI := (inverse_lt_iff_binomialRate hap hs hs1).mp hds
    have hpI : a<(p:ℝ)*binomialRate s := by
      have := (div_lt_iff₀ hpR).mp hI
      nlinarith
    exact errorProfileThreshold_linear_upper e L hs hs1 hC p hL
      ((hE s hs hs1).mono (fun _ hn=>hn.2)) hpI

#print axioms linearPowerThreshold_tendsto
end AiMath.Quantum
