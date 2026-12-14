module

public import AiMath.QuantumHammingPreparationBias
public import AiMath.QuantumHammingCoinEstimate

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

theorem initial_site_margin {n D ell alpha x b : ℝ}
    (hn : 0 < n) (ha : 0 < alpha) (ha1 : alpha ≤ 1) (hell : 0 ≤ ell)
    (hellsmall : 6*ell ≤ alpha*n/2) (hDn : D ≤ (1-alpha)*n)
    (hx : 0 ≤ x) (hxhi : x ≤ 2*ell) (hb : |b| ≤ D) :
    n/2 ≤ n-2*x ∧ |b| < n-2*x ∧
      (alpha/2)*(n-2*x) ≤ n-2*x-|b| := by
  have halpha := mul_le_mul_of_nonneg_right ha1 hn.le
  have hfour : 4*ell ≤ alpha*n/2 := by linarith
  have hgap : alpha*n/2 ≤ n-2*x-|b| := by nlinarith
  have hpos : 0 < alpha*n/2 := by positivity
  have hrn : n-2*x ≤ n := by linarith
  have hscaled := mul_le_mul_of_nonneg_left hrn (show 0 ≤ alpha/2 by positivity)
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem initial_site_beta_lower {n D ell alpha x b : ℝ}
    (hn : 0 < n) (ha : 0 < alpha) (ha1 : alpha ≤ 1) (hell : 0 ≤ ell)
    (hellsmall : 6*ell ≤ alpha*n/2) (hDn : D ≤ (1-alpha)*n)
    (hx : 0 ≤ x) (hxhi : x ≤ 2*ell) (hb : |b| ≤ D) :
    alpha/2 ≤ beta n b x := by
  obtain ⟨hr,hb',hgap⟩ := initial_site_margin hn ha ha1 hell hellsmall hDn hx hxhi hb
  exact beta_ge_relative_gap (by linarith) hb' (by positivity) hgap

theorem initial_site_bias_error {n D ell alpha x b bh E : ℝ}
    (hn : 0 < n) (ha : 0 < alpha) (ha1 : alpha ≤ 1) (hell : 0 ≤ ell)
    (hellsmall : 6*ell ≤ alpha*n/2) (hDn : D ≤ (1-alpha)*n)
    (hx : 0 ≤ x) (hxhi : x ≤ 2*ell) (hb : |b| ≤ D) (hbh : |bh| ≤ D)
    (hE : |b-bh| ≤ E) :
    |beta n b x-beta n bh x| ≤ 4*E/(alpha*n) ∧
      |mu n b x-mu n bh x| ≤ 2*E/n := by
  obtain ⟨hr,hb',hgap⟩ := initial_site_margin hn ha ha1 hell hellsmall hDn hx hxhi hb
  have hbh' := (initial_site_margin hn ha ha1 hell hellsmall hDn hx hxhi hbh).2.1
  have hB := initial_site_beta_lower hn ha ha1 hell hellsmall hDn hx hxhi hb
  have hBh := initial_site_beta_lower hn ha ha1 hell hellsmall hDn hx hxhi hbh
  have hEp : 0 ≤ E := (abs_nonneg _).trans hE
  have hrp : 0 < n-2*x := by linarith
  constructor
  · refine (beta_bias_lipschitz hrp hb' hbh' (by positivity : 0 < alpha/2) hB hBh hE).trans ?_
    calc
      _ ≤ E/((alpha/2)*(n/2)) :=
        div_le_div_of_nonneg_left hEp (by positivity)
          (mul_le_mul_of_nonneg_left hr (by positivity))
      _ = _ := by ring
  · rw [mu_bias_difference hrp]
    calc
      _ ≤ E/(n/2) := div_le_div₀ hEp hE (by positivity) hr
      _ = _ := by ring

theorem initial_site_coin_error {n D ell alpha x b bh E : ℝ}
    (hn : 0 < n) (ha : 0 < alpha) (ha1 : alpha ≤ 1) (hell : 0 ≤ ell)
    (hellsmall : 6*ell ≤ alpha*n/2) (hDn : D ≤ (1-alpha)*n)
    (hx : 0 ≤ x) (hxhi : x ≤ 2*ell) (hb : |b| ≤ D) (hbh : |bh| ≤ D)
    (hE : |b-bh| ≤ E) :
    |chiUp n b x-chiUp n bh x|+|chiDown n b x-chiDown n bh x| ≤
      2*E/n+6*E/(alpha*n) := by
  have hr := initial_site_margin hn ha ha1 hell hellsmall hDn hx hxhi hbh
  have herrors := initial_site_bias_error hn ha ha1 hell hellsmall hDn hx hxhi hb hbh hE
  have hh := coin_bias_difference_le (b:=b) (by linarith : 0 < n-2*x) hr.2.1
  have hscale := mul_le_mul_of_nonneg_left herrors.1 (by norm_num : (0:ℝ) ≤ 3/2)
  linear_combination hh+herrors.2+hscale

#print axioms initial_site_beta_lower
#print axioms initial_site_bias_error
#print axioms initial_site_coin_error
end
end AiMath.Quantum.Hamming
