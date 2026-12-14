module

public import AiMath.QuantumTailLargeThresholds

@[expose] public section

namespace AiMath.Quantum
open Filter Topology

noncomputable def normalizedProfileThreshold (e : ℕ → ℕ → ℝ) (L : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((errorProfileThreshold e n (Real.exp (-L n)):ℝ)-(n:ℝ)/2)/Real.sqrt ((n:ℝ)*L n)

theorem normalizedProfileThreshold_le_budget (e : ℕ → ℕ → ℝ) (L : ℕ → ℝ)
    {n q : ℕ} (hn : 0<n) (hL : 0<L n)
    (hq : errorProfileThreshold e n (Real.exp (-L n))≤q) :
    normalizedProfileThreshold e L n≤((q:ℝ)-(n:ℝ)/2)/Real.sqrt ((n:ℝ)*L n) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  unfold normalizedProfileThreshold
  apply (div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr (mul_pos hnR hL))).mpr
  have hqR : (errorProfileThreshold e n (Real.exp (-L n)):ℝ)≤q := by exact_mod_cast hq
  linarith

theorem budget_le_normalizedProfileThreshold (e : ℕ → ℕ → ℝ) (L : ℕ → ℝ)
    {n q : ℕ} (hn : 0<n) (hL : 0<L n)
    (hq : q≤errorProfileThreshold e n (Real.exp (-L n))) :
    ((q:ℝ)-(n:ℝ)/2)/Real.sqrt ((n:ℝ)*L n)≤normalizedProfileThreshold e L n := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  unfold normalizedProfileThreshold
  apply (div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr (mul_pos hnR hL))).mpr
  have hqR : (q:ℝ)≤errorProfileThreshold e n (Real.exp (-L n)) := by exact_mod_cast hq
  linarith

theorem normalizedProfileThreshold_subseq_le (e : ℕ → ℕ → ℝ) (L : ℕ → ℝ)
    {t ℓ : ℝ} (ht : 0≤t) (hL : Tendsto L atTop atTop)
    (hbudget : ∀ᶠ n in atTop, errorProfileThreshold e n (Real.exp (-L n))≤moderateBudget t L n)
    (u : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    (hlim : Tendsto (fun k : ℕ => normalizedProfileThreshold e L (u k)) atTop (𝓝 ℓ)) : ℓ≤t := by
  have hz := moderateBudget_normalized_tendsto ht L hL
  have hb : ∀ᶠ n in atTop, normalizedProfileThreshold e L n≤
      ((moderateBudget t L n:ℝ)-(n:ℝ)/2)/Real.sqrt ((n:ℝ)*L n) := by
    filter_upwards [hbudget,eventually_ge_atTop (1:ℕ),hL.eventually_gt_atTop 0] with n hn hn0 hLn
    exact normalizedProfileThreshold_le_budget e L (by omega) hLn hn
  exact le_of_tendsto_of_tendsto hlim (hz.comp hu) (hu.eventually hb)

theorem le_normalizedProfileThreshold_subseq (e : ℕ → ℕ → ℝ) (L : ℕ → ℝ)
    {t ℓ : ℝ} (ht : 0≤t) (hL : Tendsto L atTop atTop)
    (hbudget : ∀ᶠ n in atTop, moderateBudget t L n<errorProfileThreshold e n (Real.exp (-L n)))
    (u : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    (hlim : Tendsto (fun k : ℕ => normalizedProfileThreshold e L (u k)) atTop (𝓝 ℓ)) : t≤ℓ := by
  have hz := moderateBudget_normalized_tendsto ht L hL
  have hb : ∀ᶠ n in atTop,
      ((moderateBudget t L n:ℝ)-(n:ℝ)/2)/Real.sqrt ((n:ℝ)*L n)≤normalizedProfileThreshold e L n := by
    filter_upwards [hbudget,eventually_ge_atTop (1:ℕ),hL.eventually_gt_atTop 0] with n hn hn0 hLn
    exact budget_le_normalizedProfileThreshold e L (by omega) hLn hn.le
  exact le_of_tendsto_of_tendsto (hz.comp hu) hlim (hu.eventually hb)

/-- Integer budget brackets determine the entire normalized threshold limit. -/
theorem normalizedProfileThreshold_tendsto_of_brackets (e : ℕ → ℕ → ℝ) (L : ℕ → ℝ)
    {d : ℝ} (hd : 0<d) (hL : Tendsto L atTop atTop)
    (hlo : ∀ t : ℝ, 0<t → t<d → ∀ᶠ n in atTop,
      moderateBudget t L n<errorProfileThreshold e n (Real.exp (-L n)))
    (hhi : ∀ t : ℝ, d<t → ∀ᶠ n in atTop,
      errorProfileThreshold e n (Real.exp (-L n))≤moderateBudget t L n) :
    Tendsto (normalizedProfileThreshold e L) atTop (𝓝 d) := by
  apply tendsto_order.mpr
  constructor
  · intro a had
    obtain ⟨t,hat,htd⟩ := exists_between (show max a 0<d by exact max_lt had hd)
    have ht : 0<t := lt_of_le_of_lt (le_max_right _ _) hat
    have hat' : a<t := lt_of_le_of_lt (le_max_left _ _) hat
    have hz := moderateBudget_normalized_tendsto ht.le L hL
    have hza : ∀ᶠ n in atTop, a<((moderateBudget t L n:ℝ)-(n:ℝ)/2)/Real.sqrt ((n:ℝ)*L n) :=
      (tendsto_order.mp hz).1 _ hat'
    filter_upwards [hlo t ht htd,hza,eventually_ge_atTop (1:ℕ),hL.eventually_gt_atTop 0]
      with n hbn hzn hn0 hLn
    exact hzn.trans_le (budget_le_normalizedProfileThreshold e L (by omega) hLn hbn.le)
  · intro a hda
    obtain ⟨t,hdt,hta⟩ := exists_between hda
    have ht : 0<t := hd.trans hdt
    have hz := moderateBudget_normalized_tendsto ht.le L hL
    have hza : ∀ᶠ n in atTop, ((moderateBudget t L n:ℝ)-(n:ℝ)/2)/Real.sqrt ((n:ℝ)*L n)<a :=
      (tendsto_order.mp hz).2 _ hta
    filter_upwards [hhi t hdt,hza,eventually_ge_atTop (1:ℕ),hL.eventually_gt_atTop 0]
      with n hbn hzn hn0 hLn
    exact (normalizedProfileThreshold_le_budget e L (by omega) hLn hbn).trans_lt hzn

noncomputable def moderatePowerSlope (p : ℕ) : ℝ := (Real.sqrt (2*(p:ℝ)))⁻¹

theorem moderatePowerSlope_pos {p : ℕ} (hp : 0<p) : 0<moderatePowerSlope p := by
  unfold moderatePowerSlope
  have hpR : (0:ℝ)<p := by exact_mod_cast hp
  positivity

theorem moderatePowerSlope_square {p : ℕ} (hp : 0<p) :
    2*(p:ℝ)*(moderatePowerSlope p)^2=1 := by
  have hpR : (0:ℝ)<p := by exact_mod_cast hp
  unfold moderatePowerSlope
  rw [inv_pow,Real.sq_sqrt (by positivity)]
  exact mul_inv_cancel₀ (by positivity)

theorem below_moderatePowerSlope {p : ℕ} (hp : 0<p) {t : ℝ} (ht : 0<t)
    (htp : t<moderatePowerSlope p) : 2*(p:ℝ)*t^2<1 := by
  have hpR : (0:ℝ)<p := by exact_mod_cast hp
  have hsq := mul_self_lt_mul_self ht.le htp
  have hm := mul_lt_mul_of_pos_left hsq (show (0:ℝ)<2*p by positivity)
  have he := moderatePowerSlope_square hp
  nlinarith

theorem above_moderatePowerSlope {p : ℕ} (hp : 0<p) {t : ℝ}
    (htp : moderatePowerSlope p<t) : 1<2*(p:ℝ)*t^2 := by
  have hpR : (0:ℝ)<p := by exact_mod_cast hp
  have hsq := mul_self_lt_mul_self (moderatePowerSlope_pos hp).le htp
  have hm := mul_lt_mul_of_pos_left hsq (show (0:ℝ)<2*p by positivity)
  have he := moderatePowerSlope_square hp
  nlinarith

#print axioms normalizedProfileThreshold_tendsto_of_brackets
end AiMath.Quantum
